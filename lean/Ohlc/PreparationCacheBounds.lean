import Ohlc.PreparationCacheBits

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

theorem square_controls (w : Nat) (positive : 1≤w) : w≤w^2 ∧ 1≤w^2 :=
  ⟨Nat.le_pow (by decide),Nat.one_le_pow _ _ (by omega)⟩

theorem observed_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (cs : List Candle)
    (fields : ∀c∈cs,intWidth c.O≤w ∧ intWidth c.H≤w ∧ intWidth c.L≤w ∧ intWidth c.C≤w) :
    (observedBits a cs).bitOperations≤100*(cs.length+1)*w^2 := by
  have control := square_controls w positive
  induction cs with
  | nil => dsimp only [observedBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons c cs ih =>
    have widths := fields c List.mem_cons_self
    have tail := ih (fun z hz => fields z (List.mem_cons_of_mem c hz))
    dsimp only [observedBits,consBits,candleSize,intFieldBits]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
    omega

theorem high_bits_width (a w : Nat) (base : Int) (cs : List Candle) (hb : intWidth base≤w)
    (hc : ∀c∈cs,intWidth c.H≤w) : intWidth (highBits a base cs).value≤w := by
  rw [high_bits_value,high_value]
  rcases max_high_attained base cs with eq | ⟨c,mem,eq⟩
  · rw [eq]; exact hb
  · rw [eq]; exact hc c mem

theorem high_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (base : Int)
    (cs : List Candle) (hb : intWidth base≤w) (hc : ∀c∈cs,intWidth c.H≤w) :
    (highBits a base cs).bitOperations≤200*(cs.length+1)*w^2 := by
  have control := square_controls w positive
  induction cs with
  | nil => dsimp only [highBits,intFieldBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons c cs ih =>
    have head := hc c List.mem_cons_self
    have rest := fun z hz => hc z (List.mem_cons_of_mem c hz)
    have tail := ih rest
    have tw := high_bits_width a w base cs hb rest
    have compare := school_linear_bound (intWidth c.H) (intWidth (highBits a base cs).value) w positive head tw
    have rw : intWidth (if (compareBits c.H (highBits a base cs).value).value then
      (highBits a base cs).value else c.H)≤w := by split <;> assumption
    dsimp only [highBits,compareBits,intFieldBits]
    dsimp only [compareBits] at rw
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
    omega

theorem profile_widths (p d : Int) (b w : Nat) (hp : p.natAbs≤2^b) (hd : d.natAbs≤2^b)
    (room : b+4≤w) : ∀x∈[p,d,1,p+d,p-1,p+1,p+d-1,p+d+1],intWidth x≤w := by
  have one : 1≤2^b := Nat.one_le_pow _ _ (by decide : 0<2)
  have pd := Int.natAbs_add_le p d
  have pm := Int.natAbs_sub_le p 1
  have pp := Int.natAbs_add_le p 1
  have dm := Int.natAbs_sub_le (p+d) 1
  have dp := Int.natAbs_add_le (p+d) 1
  simp only [Int.natAbs_one] at pm pp dm dp
  intro x hx
  have bound : x.natAbs≤3*(2^b) := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp only [Int.natAbs_one]) <;> omega
  exact Nat.le_trans (small_price_width x b bound) room

theorem profile_bits_bound (a b w : Nat) (address : a≤w) (room : b+4≤w) (p d : Int)
    (hp : p.natAbs≤2^b) (hd : d.natAbs≤2^b) (tail : BitWork (List Int)) :
    (profileBits a p d tail).bitOperations≤tail.bitOperations+1000*w^2 := by
  have positive : 1≤w := by omega
  have control := square_controls w positive
  have widths := profile_widths p d b w hp hd room
  have pw := widths p (by simp)
  have dw := widths d (by simp)
  have ow := widths 1 (by simp)
  have pdw := widths (p+d) (by simp)
  have pmw := widths (p-1) (by simp)
  have ppw := widths (p+1) (by simp)
  have dmw := widths (p+d-1) (by simp)
  have dpw := widths (p+d+1) (by simp)
  have c1 := school_linear_bound (intWidth p) (intWidth 1) w positive pw ow
  have c2 := school_linear_bound (intWidth p) (intWidth d) w positive pw dw
  have c3 := school_linear_bound (intWidth (p+d)) (intWidth 1) w positive pdw ow
  dsimp only [profileBits,consBits,addBits,subBits,intFieldBits]
  omega

theorem profiles_bits_bound (a b w : Nat) (address : a≤w) (room : b+4≤w) (d : Int)
    (hd : d.natAbs≤2^b) (ps : List Int) (hp : ∀p∈ps,p.natAbs≤2^b) :
    (profilesBits a d ps).bitOperations≤1000*(ps.length+1)*w^2 := by
  have control := square_controls w (by omega)
  induction ps with
  | nil => dsimp only [profilesBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons p ps ih =>
    have tail := ih (fun z hz => hp z (List.mem_cons_of_mem p hz))
    have head := profile_bits_bound a b w address room p d (hp p List.mem_cons_self) hd (profilesBits a d ps)
    dsimp only [profilesBits]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
    omega

theorem raw_bits_bound (a b w : Nat) (address : a≤w) (room : b+4≤w) (E d : Int)
    (he : E.natAbs≤2^b) (hd : d.natAbs≤2^b) (ps : List Int) (hp : ∀p∈ps,p.natAbs≤2^b) :
    (rawBits a E d ps).bitOperations≤2000*(ps.length+1)*w^2 := by
  have tail := profiles_bits_bound a b w address room d hd ps hp
  have positive : 1≤w := by omega
  have control := square_controls w positive
  have widths := profile_widths E d b w he hd room
  have ew := widths E (by simp)
  have dw := widths d (by simp)
  have ow := widths 1 (by simp)
  have sw := widths (E+d) (by simp)
  have mw := widths (E+d-1) (by simp)
  have c1 := school_linear_bound (intWidth E) (intWidth d) w positive ew dw
  have c2 := school_linear_bound (intWidth (E+d)) (intWidth 1) w positive sw ow
  dsimp only [rawBits,consBits,addBits,subBits,intFieldBits]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
  omega

theorem clipped_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (E G : Int)
    (he : intWidth E≤w) (hg : intWidth G≤w) (xs : List Int) (hx : ∀x∈xs,intWidth x≤w) :
    (clippedBits a E G xs).bitOperations≤200*(xs.length+1)*w^2 := by
  have control := square_controls w positive
  induction xs with
  | nil => dsimp only [clippedBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons x xs ih =>
    have head := hx x List.mem_cons_self
    have tail := ih (fun z hz => hx z (List.mem_cons_of_mem x hz))
    have lo := school_linear_bound (intWidth E) (intWidth x) w positive he head
    have hi := school_linear_bound (intWidth x) (intWidth G) w positive head hg
    dsimp only [clippedBits,compareBits]
    split <;> dsimp only [consBits,intFieldBits]
    all_goals
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
      omega

theorem natural_one_width : natWidth 1=1 := by
  rw [natWidth,binary_depth_step 1 (by decide)]
  change max 1 (binaryDepth 0+1)=1
  rw [binary_depth_zero]
  rfl

theorem length_bits_bound {α : Type} (a w : Nat) (address : a≤w) (positive : 1≤w) (xs : List α)
    (size : natWidth xs.length≤w) : (lengthBits a xs).bitOperations≤100*(xs.length+1)*w^2 := by
  have control := square_controls w positive
  induction xs with
  | nil => dsimp only [lengthBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons x xs ih =>
    have tw : natWidth xs.length≤w := Nat.le_trans (nat_width_mono (by simp)) size
    have tail := ih tw
    have op := school_linear_bound (natWidth xs.length) (natWidth 1) w positive tw
      (by rw [natural_one_width]; exact positive)
    dsimp only [lengthBits,indexAddBits,natFieldBits]
    rw [length_bits_value]
    change _≤100*((x::xs).length+1)*w^2
    simp only [List.length_cons] at size
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at tail ⊢
    omega

end PrepareBit
end Ohlc
