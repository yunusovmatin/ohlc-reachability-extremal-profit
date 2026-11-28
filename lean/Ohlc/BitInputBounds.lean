import Ohlc.BitStages

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total Preparation

def minLow (base : Int) : List Candle → Int
  | [] => base
  | c::cs => min c.L (minLow base cs)

def globalLow (I : Instance) : Int := minLow I.first.L I.rest

theorem min_low_magnitude (base : Int) (bars : List Candle) (m : Nat) (hb : base.natAbs≤m)
    (hc : ∀c∈bars,c.L.natAbs≤m) : (minLow base bars).natAbs≤m := by
  induction bars with
  | nil => exact hb
  | cons c cs ih =>
    have head := hc c List.mem_cons_self
    have tail := ih (fun z hz => hc z (List.mem_cons_of_mem c hz))
    by_cases le : c.L≤minLow base cs
    · have eq : min c.L (minLow base cs)=c.L := by omega
      simpa only [minLow,eq] using head
    · have eq : min c.L (minLow base cs)=minLow base cs := by omega
      simpa only [minLow,eq] using tail

theorem global_low_magnitude (I : Instance) (b : Nat) (h : InputFits I b) :
    (globalLow I).natAbs≤2^b :=
  min_low_magnitude I.first.L I.rest (2^b) (candle_fields_magnitude I b h I.first List.mem_cons_self).2.2.1
    (fun c hc => (candle_fields_magnitude I b h c (List.mem_cons_of_mem I.first hc)).2.2.1)

theorem small_price_width (z : Int) (b : Nat) (h : z.natAbs≤3*(2^b)) : intWidth z≤b+4 := by
  have scale := Nat.mul_le_mul_right (2^b) (show 3≤4 by decide)
  have large : z.natAbs≤2^(b+2) := by
    rw [Nat.pow_add]
    change z.natAbs≤(2^b)*4
    omega
  exact magnitude_power_width z _ large

theorem raw_critical_width (I : Instance) (b : Nat) (h : InputFits I b) (x : Int)
    (hx : x∈rawCritical (observedPrices I.bars) I.params.E I.params.d) : intWidth x≤b+4 := by
  have bound := raw_critical_magnitude I b h x hx
  have one : 1≤2^b := Nat.one_le_pow _ _ (by decide : 0<2)
  apply small_price_width
  omega

theorem legal_edge_width (I : Instance) (b : Nat) (h : InputFits I b) (c : Component)
    (pad : Bool) (e : Code) (legal : Bridge.Legal I c pad e) : intWidth (weight I e)≤b+4 :=
  small_price_width _ b (legal_edge_magnitude I b h c pad e legal)

theorem nat_width_at_power (n e : Nat) (h : n≤2^e) : natWidth n≤e+1 := by
  apply nat_width_of_magnitude _ _ (by omega)
  have positive : 1≤2^e := Nat.one_le_pow _ _ (by decide : 0<2)
  rw [Nat.pow_succ,Nat.mul_two]
  omega

theorem candle_count_width (I : Instance) : natWidth (N I)≤countLog I+1 :=
  nat_width_at_power _ _ (Nat.le_trans (by omega) (count_power_bound I))

theorem rank_label_width (I : Instance) (i : Bridge.Index I) :
    natWidth (rank I (Bridge.decode I i))≤countLog I+2 := by
  have rbound := Bridge.index_rank_bound I i
  have power := count_power_bound I
  have scaled := Nat.mul_le_mul_left 2 power
  have bound : rank I (Bridge.decode I i)≤2^(countLog I+1) := by
    rw [Nat.pow_succ,Nat.mul_two]
    omega
  exact nat_width_at_power _ _ bound

theorem candidate_count_width (I : Instance) (c : Component) :
    natWidth (paddedCandidates I c).length≤3*countLog I+12 := by
  have size := padded_cubic_bound I c
  let A := N I+1
  have one : 1≤A^3 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  have cubic := Nat.pow_le_pow_left (count_power_bound I) 3
  have eq : (2^(countLog I))^3=2^(3*countLog I) := by
    rw [←Nat.pow_mul]
    congr 1
    omega
  rw [eq] at cubic
  have len : (paddedCandidates I c).length≤1401*A^3 := by
    have eq : (N I+1)*((N I+1)*(N I+1))=A^3 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,A]; ac_rfl
    rw [eq] at size
    omega
  have scaled := Nat.mul_le_mul (show 1401≤2048 by decide) cubic
  have limit : (paddedCandidates I c).length≤2^(3*countLog I+11) := by
    rw [Nat.pow_add]
    change (paddedCandidates I c).length≤2^(3*countLog I)*2048
    dsimp only [A] at len
    omega
  exact nat_width_at_power _ _ limit

theorem count_log_positive (I : Instance) : 1≤countLog I := by
  have bound := count_power_bound I
  have positive : 1≤N I := by change 1≤(I.first::I.rest).length; simp
  by_cases zero : countLog I=0
  · rw [zero] at bound; simp only [Nat.pow_zero] at bound; omega
  · omega

def combinedWidth (I : Instance) (b : Nat) : Nat := b+ceilLog2 (I.params.K+1)+countLog I

theorem linear_width_envelope (I : Instance) (b : Nat) (h : InputFits I b) :
    priceProfitWidth I b+1≤5*combinedWidth I b := by
  have input := input_width_positive I b h
  have quota := quota_depth_positive I.params
  rw [←ceil_log2_quota] at quota
  have count := count_log_positive I
  dsimp only [priceProfitWidth,combinedWidth]
  omega

/-- A failed shortcut, not a counterexample to the complexity theorem: the
    checker evaluates a gain even for an arbitrary illegal, noncandidate code. -/
theorem noncandidate_gain_is_not_input_bounded :
    let I := Bridge.Regression.I
    let C := (buildCache I).value
    let e := Code.firstLoss 0 .waiting 1000
    InputFits I 4 ∧
    (evaluateEdge I C .quotaLoss false e).value.allowed=false ∧
    (evaluateEdge I C .quotaLoss false e).value.gain=994 ∧
    (weight I e).natAbs>3*(2^4) ∧ e∉paddedCandidates I .quotaLoss := by
  dsimp only [InputFits]
  constructor
  · change intWidth 3≤4 ∧ intWidth 3≤4 ∧ ∀p∈[2,5,0,2],intWidth p≤4
    simp [intWidth,natWidth,binary_depth_log]
    simp [Nat.log2_def]
  · decide

end Bit
end Ohlc
