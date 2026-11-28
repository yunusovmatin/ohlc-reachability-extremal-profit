import Ohlc.StorageAllocate

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

structure Wire (q : Nat) where
  tag : Word q
  payload : Word q
  deriving DecidableEq

def decodeWire {q : Nat} (w : Wire q) : Weight :=
  if w.tag.val=0 then .infinity else if w.tag.val=1 then .finite (.ofNat w.payload.val) else .finite (.negSucc w.payload.val)

def infinityWire (q : Nat) : Wire q := ⟨zeroWord q,zeroWord q⟩

def Fits (q : Nat) : Weight → Prop
  | .infinity => True
  | .finite z => z.natAbs<2^q

def encodeWeight (q : Nat) (large : 2<2^q) : (w : Weight) → Fits q w → Wire q
  | .infinity,_ => infinityWire q
  | .finite (.ofNat n),h => ⟨⟨1,by omega⟩,⟨n,h⟩⟩
  | .finite (.negSucc n),h => ⟨⟨2,large⟩,⟨n,by change n+1<2^q at h; omega⟩⟩

theorem decode_infinity (q : Nat) : decodeWire (infinityWire q)=.infinity := rfl

theorem decode_encode_weight (q : Nat) (large : 2<2^q) (w : Weight) (h : Fits q w) :
    decodeWire (encodeWeight q large w h)=w := by
  cases w with
  | infinity => rfl
  | finite z => cases z <;> rfl

theorem wire_width {q : Nat} (positive : 1≤q) (w : Wire q) :
    wordWidth (decodeWire w)≤q+3 := by
  have p := word_width positive w.payload
  have abs : w.payload.val+1≤2^q := by have h := w.payload.isLt; omega
  have np := nat_width_at_power _ _ abs
  change natWidth w.payload.val.succ≤q+1 at np
  dsimp only [decodeWire]
  split
  · dsimp only [wordWidth]; omega
  · split
    · dsimp only [wordWidth,intWidth,Int.natAbs]; omega
    · dsimp only [wordWidth,intWidth,Int.natAbs]; omega

def preferLeft : Weight → Weight → Bool
  | .infinity,_ => false
  | .finite _,.infinity => true
  | .finite a,.finite b => decide (a≤b)

theorem prefer_left_choose (a b : Weight) : (if preferLeft a b then a else b)=choose a b := by
  cases a with
  | infinity => cases b <;> rfl
  | finite a =>
    cases b with
    | infinity => rfl
    | finite b => by_cases h : a≤b <;> simp [preferLeft,choose,h,Int.min_def]

def chooseWire {q : Nat} (a b : Wire q) : BitWork (Wire q) :=
  ⟨if preferLeft (decodeWire a) (decodeWire b) then a else b,4*fee q⟩

theorem choose_wire_value {q : Nat} (a b : Wire q) :
    decodeWire (chooseWire a b).value=choose (decodeWire a) (decodeWire b) := by
  dsimp only [chooseWire]
  split
  · rename_i h; have eq := prefer_left_choose (decodeWire a) (decodeWire b); simpa only [h,if_true] using eq
  · rename_i h; have eq := prefer_left_choose (decodeWire a) (decodeWire b); simpa only [h,if_false] using eq

theorem fee_covers_primitives (q : Nat) (positive : 1≤q) (a : Address q) (x : Word q) :
    school (natWidth a.segment.val+natWidth a.offset.val+2) (natWidth x.val+2)≤fee q := by
  have s := word_width positive a.segment
  have o := word_width positive a.offset
  have v := word_width positive x
  have sum : (natWidth a.segment.val+natWidth a.offset.val+2)+(natWidth x.val+2)+1≤4*(q+3) := by omega
  have squared := Nat.pow_le_pow_left sum 2
  rw [Nat.mul_pow] at squared
  have scaled := Nat.mul_le_mul_left 8 squared
  dsimp only [school,fee]
  simp only [Nat.reducePow,Nat.mul_assoc] at scaled ⊢
  omega

theorem choose_fee_covers (q : Nat) (positive : 1≤q) (a b : Wire q) :
    school (wordWidth (decodeWire a)) (wordWidth (decodeWire b))≤fee q := by
  have aw := wire_width positive a
  have bw := wire_width positive b
  have sum : wordWidth (decodeWire a)+wordWidth (decodeWire b)+1≤3*(q+3) := by omega
  have sq := Nat.pow_le_pow_left sum 2
  rw [Nat.mul_pow] at sq
  have scaled := Nat.mul_le_mul_left 8 sq
  dsimp only [school,fee]
  simp only [Nat.reducePow,Nat.mul_assoc] at scaled ⊢
  omega

end Storage
end Ohlc
