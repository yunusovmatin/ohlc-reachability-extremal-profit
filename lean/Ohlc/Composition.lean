import Ohlc.Accounting
import Ohlc.Guards

set_option autoImplicit false

namespace Ohlc

def observedPrices (bars : List Candle) : List Int :=
  bars.flatMap (fun b => [b.O, b.H, b.L, b.C])

theorem observed_prices_length (bars : List Candle) :
    (observedPrices bars).length = 4 * bars.length := by
  induction bars with
  | nil => rfl
  | cons b bs ih =>
    simp only [observedPrices, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at *
    omega

theorem critical_candle_bound (bars : List Candle) (E d G : Int) :
    (critical (observedPrices bars) E d G).length ≤ 24 * bars.length + 3 := by
  have h := critical_length_bound (observedPrices bars) E d G
  rw [observed_prices_length] at h
  omega

def roundControl (r : Int → Int) : Control → Control
  | .active j h => .active j (r h)
  | .waiting j => .waiting j
  | .disabled j => .disabled j

theorem round_entries (r : Int → Int) (c : Control) :
    (roundControl r c).entries = c.entries := by cases c <;> rfl

theorem round_completed (r : Int → Int) (c : Control) :
    (roundControl r c).completed = c.completed := by cases c <;> rfl

theorem round_inventory (r : Int → Int) (c : Control) :
    (roundControl r c).isActive = c.isActive := by cases c <;> rfl

theorem round_disabled_iff (r : Int → Int) (c : Control) (j : Nat) :
    roundControl r c = .disabled j ↔ c = .disabled j := by
  cases c <;> simp [roundControl]

/-- A relation on full boundary states: cash is ordered, never independently rounded. -/
def RoundedBelow (r : Int → Int) (s t : State) : Prop :=
  t.control = roundControl r s.control ∧ t.cash ≤ s.cash

def RoundedAbove (r : Int → Int) (s t : State) : Prop :=
  t.control = roundControl r s.control ∧ s.cash ≤ t.cash

theorem rounded_below_mark (P : Params) (r : Int → Int) (C : Int) {s t : State}
    (h : RoundedBelow r s t) : marked P C t ≤ marked P C s := by
  apply marked_cash_monotone P C t s
  · rw [h.1, round_inventory]
  · exact h.2

theorem rounded_above_mark (P : Params) (r : Int → Int) (C : Int) {s t : State}
    (h : RoundedAbove r s t) : marked P C s ≤ marked P C t := by
  apply marked_cash_monotone P C s t
  · rw [h.1, round_inventory]
  · exact h.2

theorem rounded_incoming_valid (P : Params) {prices : List Int} {G : Int}
    {r : Int → Int} (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    {p : Int} {s t : State} (hp : p ∈ prices) (hs : ValidAt P p s)
    (hb : PeakBound G s) (ht : t.control = roundControl r s.control) :
    ValidAt P p t := by
  obtain ⟨ctl, cash⟩ := s
  obtain ⟨ctl', cash'⟩ := t
  cases ctl with
  | waiting j =>
    change ctl' = .waiting j at ht
    subst ctl'
    exact hs
  | disabled j =>
    change ctl' = .disabled j at ht
    subst ctl'
    exact hs
  | active j h =>
    have hh : P.E ≤ h ∧ h ≤ G := ⟨hs.2.2.1, hb⟩
    have hg := incoming_validity_preserved R hh hp
      (show max P.E p ≤ h ∧ h - P.d < p by
        simp only [ValidAt] at hs
        omega)
    change ctl' = .active j (r h) at ht
    subst ctl'
    exact ⟨hs.1, hs.2.1, by omega, by omega, hg.2⟩

theorem candle_peak_bound (P : Params) {G : Int} (b : Candle)
    {s t : State} (hs : PeakBound G s) (hH : b.H ≤ G)
    (step : CandleStep P b s t) : PeakBound G t := by
  obtain ⟨path, rfl⟩ := step
  apply run_peak_bound P hs
  intro y hy
  have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
  omega

theorem horizon_peak_bound (P : Params) {G p q : Int} {s t : State}
    {bars : List Candle} (run : HorizonRun P p s bars q t)
    (hs : PeakBound G s) (hh : ∀ b ∈ bars, b.H ≤ G) : PeakBound G t := by
  induction run with
  | nil => exact hs
  | @cons p s b bs q t ho path tail ih =>
    apply ih
    · exact candle_peak_bound P b hs (hh b (by simp)) ⟨path, rfl⟩
    · exact fun z hz => hh z (by simp [hz])

/-- This hypothesis asserts actual path lifting. It is NOT proved for rounding here. -/
def CandleLifts (P : Params) (Rel : Int → State → State → Prop) (b : Candle) : Prop :=
  ∀ s t s', CandleStep P b s t → Rel b.O s s' →
    ∃ t', CandleStep P b s' t' ∧ Rel b.C t t'

/-- Generic concatenation, explicitly conditional on the missing local lifting theorem. -/
theorem conditional_horizon_lift (P : Params) (Rel : Int → State → State → Prop)
    {p q : Int} {s t s' : State} {bars : List Candle}
    (run : HorizonRun P p s bars q t)
    (lifts : ∀ b ∈ bars, CandleLifts P Rel b) (related : Rel p s s') :
    ∃ t', HorizonRun P p s' bars q t' ∧ Rel q t t' := by
  induction run generalizing s' with
  | nil =>
    exact ⟨s', .nil _ _, related⟩
  | @cons p s b bs q t ho path tail ih =>
    obtain ⟨mid, ⟨path', hmid⟩, hrel⟩ :=
      lifts b (by simp) s (runTicks P s path.ticks) s' ⟨path, rfl⟩
        (by simpa only [ho] using related)
    obtain ⟨out, hr, hout⟩ := ih (fun z hz => lifts z (by simp [hz])) hrel
    rw [← hmid] at hr
    exact ⟨out, .cons ho path' hr, hout⟩

end Ohlc
