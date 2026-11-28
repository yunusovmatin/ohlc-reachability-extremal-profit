import Ohlc.Composition

set_option autoImplicit false

namespace Ohlc

def maxHigh (base : Int) : List Candle → Int
  | [] => base
  | b :: bs => max b.H (maxHigh base bs)

theorem max_high_base (base : Int) (bars : List Candle) : base ≤ maxHigh base bars := by
  induction bars with
  | nil => exact Int.le_refl _
  | cons b bs ih => simp only [maxHigh]; omega

theorem max_high_bounds (base : Int) (bars : List Candle) :
    ∀ b ∈ bars, b.H ≤ maxHigh base bars := by
  induction bars with
  | nil => simp
  | cons b bs ih =>
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z; simp only [maxHigh]; omega
    · have hi := ih z hz
      simp only [maxHigh]; omega

theorem max_high_attained (base : Int) (bars : List Candle) :
    maxHigh base bars = base ∨ ∃ b ∈ bars, maxHigh base bars = b.H := by
  induction bars with
  | nil => exact Or.inl rfl
  | cons b bs ih =>
    by_cases he : b.H ≤ maxHigh base bs
    · have eq : maxHigh base (b :: bs) = maxHigh base bs := by
        simp only [maxHigh]; omega
      rw [eq]
      rcases ih with ih | ⟨z, hz, ih⟩
      · exact Or.inl ih
      · exact Or.inr ⟨z, List.mem_cons_of_mem b hz, ih⟩
    · exact Or.inr ⟨b, List.mem_cons_self,
        by simp only [maxHigh]; omega⟩

def Instance.globalHigh (I : Instance) : Int := maxHigh I.first.H I.rest
def Instance.critical (I : Instance) : List Int :=
  Ohlc.critical (observedPrices I.bars) I.params.E I.params.d I.globalHigh
def Instance.floorPeak (I : Instance) (x : Int) : Int :=
  lower I.params.E x I.critical
def Instance.ceilPeak (I : Instance) (x : Int) : Int :=
  upper I.globalHigh x I.critical

theorem observed_high_mem {b : Candle} {bars : List Candle} (hb : b ∈ bars) :
    b.H ∈ observedPrices bars := by
  exact List.mem_flatMap.mpr ⟨b, hb, by simp⟩

theorem global_high_bounds (I : Instance) :
    ∀ b ∈ I.bars, b.H ≤ I.globalHigh := by
  intro b hb
  rcases List.mem_cons.mp hb with hb | hb
  · subst b; exact max_high_base I.first.H I.rest
  · exact max_high_bounds I.first.H I.rest b hb

theorem global_high_observed (I : Instance) :
    I.globalHigh ∈ observedPrices I.bars := by
  rcases max_high_attained I.first.H I.rest with hi | ⟨b, hb, hi⟩
  · change maxHigh I.first.H I.rest ∈ observedPrices I.bars
    rw [hi]
    exact observed_high_mem List.mem_cons_self
  · change maxHigh I.first.H I.rest ∈ observedPrices I.bars
    rw [hi]
    exact observed_high_mem (List.mem_cons_of_mem I.first hb)

theorem instance_floor_spec (I : Instance) (he : I.params.E ≤ I.globalHigh) :
    RoundSpec I.critical I.params.E I.globalHigh I.floorPeak :=
  actual_lower_spec he

theorem instance_ceil_spec (I : Instance) (he : I.params.E ≤ I.globalHigh) :
    RoundSpec I.critical I.params.E I.globalHigh I.ceilPeak :=
  actual_upper_spec he (global_high_observed I)

theorem instance_critical_bound (I : Instance) :
    I.critical.length ≤ 24 * I.bars.length + 3 :=
  critical_candle_bound I.bars I.params.E I.params.d I.globalHigh

theorem execution_peak_bound (I : Instance) (e : Execution I) :
    PeakBound I.globalHigh e.terminal :=
  horizon_peak_bound I.params e.run (by trivial) (global_high_bounds I)

theorem run_waiting_below (P : Params) (j : Nat) (R : Int) (ys : List Int)
    (hy : ∀ y ∈ ys, y < P.E) :
    runTicks P ⟨.waiting j, R⟩ ys = ⟨.waiting j, R⟩ := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have he : y ≠ P.E := by have := hy y (by simp); omega
    simp only [runTicks, waiting_nonentry P j R y he]
    exact ih (fun z hz => hy z (by simp [hz]))

theorem horizon_waiting_below (P : Params) {p q : Int} {s t : State}
    {bars : List Candle} (run : HorizonRun P p s bars q t)
    (j : Nat) (R : Int) (hs : s = ⟨.waiting j, R⟩)
    (hh : ∀ b ∈ bars, b.H < P.E) : t = ⟨.waiting j, R⟩ := by
  induction run with
  | nil => exact hs
  | @cons p s b bs q t ho path tail ih =>
    apply ih
    · rw [hs]
      apply run_waiting_below
      intro y hy
      have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
      have he := hh b (by simp)
      omega
    · exact fun z hz => hh z (by simp [hz])

theorem execution_no_entry (I : Instance) (e : Execution I)
    (hG : I.globalHigh < I.params.E) : e.terminal = initial := by
  apply horizon_waiting_below I.params e.run 0 0 rfl
  intro b hb
  have hi := global_high_bounds I b hb
  omega

theorem below_entry_objectives (I : Instance) (e : Execution I)
    (hG : I.globalHigh < I.params.E) :
    realisedProfit I e = 0 ∧ markedProfit I e = 0 ∧ ¬ EndsAtQuota I e := by
  have h := execution_no_entry I e hG
  simp [realisedProfit, markedProfit, EndsAtQuota, h, initial, marked, Control.isActive]

end Ohlc
