import Ohlc.TotalTheorem

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

def natWidth (n : Nat) : Nat := max 1 (binaryDepth n)
def intWidth (z : Int) : Nat := 1+natWidth z.natAbs

def InputFits (I : Instance) (b : Nat) : Prop :=
  intWidth I.params.E≤b ∧ intWidth I.params.d≤b ∧
    ∀p∈observedPrices I.bars,intWidth p≤b

theorem nat_width_positive (n : Nat) : 1≤natWidth n := by unfold natWidth; omega
theorem int_width_positive (z : Int) : 2≤intWidth z := by
  have h := nat_width_positive z.natAbs
  unfold intWidth; omega

theorem nat_magnitude (n : Nat) : n<2^(natWidth n) := by
  by_cases zero : n=0
  · subst n; simp [natWidth,binary_depth_zero]
  · have depth : 1≤binaryDepth n := by rw [binary_depth_step n zero]; omega
    rw [natWidth,Nat.max_eq_right depth,binary_depth_log,if_neg zero]
    exact Nat.lt_log2_self

theorem nat_width_of_magnitude (n w : Nat) (positive : 1≤w) (small : n<2^w) : natWidth n≤w := by
  by_cases zero : n=0
  · subst n; simp only [natWidth,binary_depth_zero]; omega
  · have log := (Nat.log2_lt zero).mpr small
    rw [natWidth,binary_depth_log,if_neg zero]
    omega

theorem nat_magnitude_of_width (n w : Nat) (h : natWidth n≤w) : n<2^w :=
  Nat.lt_of_lt_of_le (nat_magnitude n) (Nat.pow_le_pow_right (by decide : 0<2) h)

theorem int_magnitude (z : Int) (b : Nat) (h : intWidth z≤b) : z.natAbs<2^b := by
  have mag := nat_magnitude z.natAbs
  have width : natWidth z.natAbs≤b := by unfold intWidth at h; omega
  exact Nat.lt_of_lt_of_le mag (Nat.pow_le_pow_right (by decide : 0<2) width)

theorem int_width_of_magnitude (z : Int) (w : Nat) (positive : 1≤w) (small : z.natAbs<2^w) :
    intWidth z≤w+1 := by
  have width := nat_width_of_magnitude z.natAbs w positive small
  unfold intWidth; omega

theorem signed_width_negation (z : Int) : intWidth (-z)=intWidth z := by simp [intWidth]

theorem input_width_positive (I : Instance) (b : Nat) (h : InputFits I b) : 2≤b :=
  Nat.le_trans (int_width_positive I.params.E) h.1

theorem input_entry_magnitude (I : Instance) (b : Nat) (h : InputFits I b) :
    I.params.E.natAbs<2^b := int_magnitude _ _ h.1

theorem input_distance_magnitude (I : Instance) (b : Nat) (h : InputFits I b) :
    I.params.d.natAbs<2^b := int_magnitude _ _ h.2.1

theorem input_observed_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (p : Int) (mem : p∈observedPrices I.bars) : p.natAbs<2^b :=
  int_magnitude _ _ (h.2.2 p mem)

theorem quota_width (P : Params) : natWidth P.K=ceilLog2 (P.K+1) := by
  have pos := quota_depth_positive P
  rw [natWidth,Nat.max_eq_right pos,ceil_log2_quota]

theorem power_quota_width (r : Nat) : natWidth (2^r)=r+1 := by
  have nonzero : 2^r≠0 := Nat.ne_of_gt (Nat.pow_pos (by decide : 0<2))
  rw [natWidth,binary_depth_log,if_neg nonzero,Nat.log2_two_pow]
  omega

end Bit
end Ohlc
