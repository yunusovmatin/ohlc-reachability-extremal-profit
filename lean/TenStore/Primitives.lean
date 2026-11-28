import TenStore.Directory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore PowerStore

theorem fits_width {q : Nat} (large : 12<2^q) (w : Weight) (fit : Fits q w) : wordWidth w≤q+3 := by
 have pos : 1≤q:=by cases q with | zero=>simp at large | succ k=>omega
 have h:=wire_width pos (encodeWeight q (by omega) w fit)
 rw [decode_encode_weight] at h;exact h

theorem choose_fits {q : Nat} (a b : Weight) (ha : Fits q a) (hb : Fits q b) : Fits q (choose a b) := by
 cases a with
 | infinity=>rw [choose_infinity_left];exact hb
 | finite x=>
  cases b with
  | infinity=>exact ha
  | finite y=>
   dsimp only [choose]
   by_cases h : x≤y
   · rw [Int.min_eq_left h];exact ha
   · rw [Int.min_eq_right (by omega : y≤x)];exact hb

theorem max_fits {q : Nat} (a b : Weight) (ha : Fits q a) (hb : Fits q b) : Fits q (maxChoose a b):=
 negate_fits _ (choose_fits _ _ (negate_fits _ ha) (negate_fits _ hb))

theorem choose_bits_cost {q : Nat} (large : 12<2^q) (a b : Weight) (ha : Fits q a) (hb : Fits q b) :
 (chooseBits a b).bitOperations≤fee q :=
 padded_school q _ _ (by have h:=fits_width large a ha;omega) (by have h:=fits_width large b hb;omega)

def maxBits (q : Nat) (a b : Weight) : BitWork Weight:=
 let na:=negateBits a
 let nb:=negateBits b
 let chosen:=chooseBits na.value nb.value
 let out:=negateBits chosen.value
 ⟨out.value,na.bitOperations+nb.bitOperations+chosen.bitOperations+out.bitOperations+8*fee q⟩

theorem max_bits_value (q : Nat) (a b : Weight) : (maxBits q a b).value=maxChoose a b:=rfl

theorem max_bits_cost {q : Nat} (large : 12<2^q) (a b : Weight) (ha : Fits q a) (hb : Fits q b) :
 (maxBits q a b).bitOperations≤12*fee q := by
 have wa:=fits_width large a ha;have wb:=fits_width large b hb
 have wan:=fits_width large (negate a) (negate_fits a ha)
 have wbn:=fits_width large (negate b) (negate_fits b hb)
 have wc:=fits_width large (choose (negate a) (negate b)) (choose_fits _ _ (negate_fits a ha) (negate_fits b hb))
 have n1:=padded_school q (wordWidth a) 1 (by omega) (by omega)
 have n2:=padded_school q (wordWidth b) 1 (by omega) (by omega)
 have ch:=padded_school q (wordWidth (negate a)) (wordWidth (negate b)) (by omega) (by omega)
 have n3:=padded_school q (wordWidth (choose (negate a) (negate b))) 1 (by omega) (by omega)
 change school (wordWidth a) 1+school (wordWidth b) 1+
  school (wordWidth (negate a)) (wordWidth (negate b))+
  school (wordWidth (choose (negate a) (negate b))) 1+8*fee q≤_
 omega

def infinityBits (q : Nat) (w : Weight) : BitWork Bool:=
 ⟨decide (w=.infinity),4*fee q⟩

def assembledValue (v : Ten Weight) : Scatter.Results:=
 ⟨choose v.a (choose v.b v.c),maxChoose v.d (maxChoose v.e v.f),
  choose v.g v.h,maxChoose v.i v.j,decide (choose v.g v.h=.infinity)⟩

theorem assembled_expected (I : Instance) : assembledValue (expected I)=Preparation.evaluate I:=rfl
end Ohlc.TenStore
