import Ohlc.BitActual

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

def countLog (I : Instance) : Nat := ceilLog2 (N I+1)
def priceProfitWidth (I : Instance) (b : Nat) : Nat :=
  b+ceilLog2 (I.params.K+1)+2*countLog I+12

theorem nat_width_mono {a b : Nat} (h : a≤b) : natWidth a≤natWidth b := by
  apply nat_width_of_magnitude a (natWidth b) (nat_width_positive b)
  exact Nat.lt_of_le_of_lt h (nat_magnitude b)

theorem int_width_bounded {m : Nat} {z : Int} (h : z.natAbs≤m) : intWidth z≤1+natWidth m := by
  have mono := nat_width_mono h
  unfold intWidth
  omega

theorem magnitude_power_width (z : Int) (e : Nat) (h : z.natAbs≤2^e) : intWidth z≤e+2 := by
  have pos : 1≤2^e := Nat.one_le_pow _ _ (by decide : 0<2)
  have bigger : z.natAbs<2^(e+1) := by rw [Nat.pow_succ,Nat.mul_two]; omega
  have out := int_width_of_magnitude z (e+1) (by omega) bigger
  omega

theorem count_power_bound (I : Instance) : N I+1≤2^(countLog I) :=
  (ceil_log2_characterisation (N I+1) (by omega)).1

theorem graph_size_width_power (I : Instance) : graphSize I+1≤2^(2*countLog I+6) := by
  have size := Efficient.dimension_bound I
  change graphSize I≤32*((N I+1)*(N I+1)) at size
  have one : 1≤(N I+1)*(N I+1) := by
    have h := Nat.mul_le_mul (show 1≤N I+1 by omega) (show 1≤N I+1 by omega)
    simpa using h
  have plus : graphSize I+1≤33*((N I+1)*(N I+1)) := by omega
  have square := Nat.mul_le_mul (count_power_bound I) (count_power_bound I)
  have scaled := Nat.mul_le_mul (show 33≤64 by decide) square
  have eq : 64*(2^(countLog I)*2^(countLog I))=2^(2*countLog I+6) := by
    rw [show 2*countLog I=countLog I+countLog I by omega,Nat.pow_add,Nat.pow_add]
    have sixtyfour : 2^6=64 := rfl
    rw [sixtyfour]
    ac_rfl
  rw [eq] at scaled
  omega

theorem envelope_power_bound (I : Instance) (b : Nat) :
    matrixEnvelope I b≤2^(b+ceilLog2 (I.params.K+1)+2*countLog I+10) := by
  have quota := (ceil_log2_characterisation (I.params.K+1) (by omega)).1
  have size := graph_size_width_power I
  have weight : 9*(2^b)≤2^(b+4) := by
    have h := Nat.mul_le_mul_right (2^b) (show 9≤16 by decide)
    rw [Nat.pow_add]
    change 9*(2^b)≤(2^b)*16
    omega
  have all := Nat.mul_le_mul quota (Nat.mul_le_mul size weight)
  have eq : 2^(ceilLog2 (I.params.K+1))*(2^(2*countLog I+6)*2^(b+4))=
      2^(b+ceilLog2 (I.params.K+1)+2*countLog I+10) := by
    rw [←Nat.pow_add,←Nat.pow_add]
    congr 1
    omega
  rw [eq] at all
  exact all

theorem matrix_value_width (I : Instance) (b : Nat) (w : Int) (h : w.natAbs≤matrixEnvelope I b) :
    intWidth w≤priceProfitWidth I b :=
  magnitude_power_width w _ (Nat.le_trans h (envelope_power_bound I b))

theorem actual_output_widths (I : Instance) (b : Nat) (h : InputFits I b) (w : Int) :
    ((evaluateWork I).value.markedLo=.finite w ∨ (evaluateWork I).value.markedHi=.finite w ∨
     (evaluateWork I).value.quotaLo=.finite w ∨ (evaluateWork I).value.quotaHi=.finite w) →
    intWidth w≤priceProfitWidth I b := by
  have all := actual_output_magnitudes I b h
  intro finite
  apply matrix_value_width I b w
  rcases finite with eq | eq | eq | eq
  · simpa only [eq,Bounded] using all.1
  · simpa only [eq,Bounded] using all.2.1
  · simpa only [eq,Bounded] using all.2.2.1
  · simpa only [eq,Bounded] using all.2.2.2

theorem graph_index_width (I : Instance) (i : Bridge.Index I) : natWidth i.val≤2*countLog I+7 := by
  have size := graph_size_width_power I
  have lt := i.isLt
  apply nat_width_of_magnitude _ _ (by omega)
  change i.val<2^(2*countLog I+7)
  have larger := Nat.pow_le_pow_right (by decide : 0<2)
    (show 2*countLog I+6≤2*countLog I+7 by omega)
  have sz : graphSize I=(Bridge.vertices I).length := rfl
  rw [sz] at size
  omega

end Bit
end Ohlc
