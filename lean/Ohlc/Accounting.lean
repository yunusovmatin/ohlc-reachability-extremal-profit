import Ohlc.Semantics

set_option autoImplicit false

namespace Ohlc

def shiftCash (s : State) (a : Int) : State := ⟨s.control, s.cash + a⟩

theorem tick_cash_translation (P : Params) (s : State) (y a : Int) :
    tick P (shiftCash s a) y = shiftCash (tick P s y) a := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j =>
    by_cases he : y = P.E <;> simp [tick, shiftCash, he]
  | active j h =>
    by_cases he : y = h - P.d
    · have ha : R + a + (h - P.d - P.E) = R + (h - P.d - P.E) + a := by omega
      simp [tick, shiftCash, he, ha]
    · simp [tick, shiftCash, he]
  | disabled j => rfl

theorem run_cash_translation (P : Params) (s : State) (ys : List Int) (a : Int) :
    runTicks P (shiftCash s a) ys = shiftCash (runTicks P s ys) a := by
  induction ys generalizing s with
  | nil => rfl
  | cons y ys ih => simpa only [runTicks, tick_cash_translation] using ih (tick P s y)

/-- Only real stop events are recorded, not peak updates or candle boundaries. -/
def stopPeak (P : Params) (s : State) (y : Int) : Option Int :=
  match s.control with
  | .active _ h => if y = h - P.d then some h else none
  | _ => none

def exitPeaks (P : Params) : State → List Int → List Int
  | _, [] => []
  | s, y :: ys =>
      match stopPeak P s y with
      | none => exitPeaks P (tick P s y) ys
      | some h => h :: exitPeaks P (tick P s y) ys

def gains (P : Params) : List Int → Int
  | [] => 0
  | h :: hs => (h - P.E - P.d) + gains P hs

theorem tick_cash (P : Params) (s : State) (y : Int) :
    (tick P s y).cash =
      s.cash + (match stopPeak P s y with
                | none => 0
                | some h => h - P.E - P.d) := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j => by_cases he : y = P.E <;> simp [tick, stopPeak, he]
  | active j h =>
    by_cases hs : y = h - P.d
    · have gain : h - P.d - P.E = h - P.E - P.d := by omega
      simp [tick, stopPeak, hs, gain]
    · simp [tick, stopPeak, hs]
  | disabled j => simp [tick, stopPeak]

theorem run_cash_formula (P : Params) (s : State) (ys : List Int) :
    (runTicks P s ys).cash = s.cash + gains P (exitPeaks P s ys) := by
  induction ys generalizing s with
  | nil => simp [runTicks, exitPeaks, gains]
  | cons y ys ih =>
    rw [runTicks, ih, tick_cash]
    cases hp : stopPeak P s y with
    | none => simp [exitPeaks, hp]
    | some h =>
      simp only [exitPeaks, hp, gains]
      exact Int.add_assoc _ _ _

def Control.completed : Control → Nat
  | .active j _ => j - 1
  | .waiting j | .disabled j => j

def stopped (P : Params) (s : State) (y : Int) : Nat :=
  match stopPeak P s y with
  | none => 0
  | some _ => 1

theorem tick_completed (P : Params) {p y : Int} {s : State}
    (hs : ValidAt P p s) :
    (tick P s y).control.completed = s.control.completed + stopped P s y := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j =>
    by_cases he : y = P.E <;>
      simp [tick, Control.completed, stopPeak, stopped, he]
  | active j h =>
    have hj : 1 ≤ j := hs.1
    by_cases he : y = h - P.d
    · by_cases hr : h - P.d < P.E ∧ j < P.K <;>
        simp [tick, Control.completed, stopPeak, stopped, he, hr] <;> omega
    · simp [tick, Control.completed, stopPeak, stopped, he]
  | disabled j => simp [tick, Control.completed, stopPeak, stopped]

theorem run_completed (P : Params) {p : Int} {s : State} {ys : List Int}
    (hs : ValidAt P p s) (hu : UnitWalkFrom p ys) :
    (runTicks P s ys).control.completed =
      s.control.completed + (exitPeaks P s ys).length := by
  induction ys generalizing p s with
  | nil => simp [runTicks, exitPeaks]
  | cons y ys ih =>
    have hc := tick_completed P (y := y) hs
    have tail := ih (tick_valid P hs hu.1) hu.2
    simp only [runTicks]
    rw [tail, hc]
    cases hp : stopPeak P s y with
    | none => simp [exitPeaks, stopped, hp]
    | some h => simp [exitPeaks, stopped, hp]; omega

theorem tick_entries_monotone (P : Params) (s : State) (y : Int) :
    s.control.entries ≤ (tick P s y).control.entries := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j => by_cases he : y = P.E <;> simp [tick, he, Control.entries]
  | active j h =>
    by_cases he : y = h - P.d
    · by_cases hr : h - P.d < P.E ∧ j < P.K <;> simp [tick, he, hr, Control.entries]
    · simp [tick, he, Control.entries]
  | disabled j => simp [tick, Control.entries]

theorem run_entries_monotone (P : Params) (s : State) (ys : List Int) :
    s.control.entries ≤ (runTicks P s ys).control.entries := by
  induction ys generalizing s with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (tick_entries_monotone P s y) (ih _)

def PeakBound (G : Int) (s : State) : Prop :=
  match s.control with
  | .active _ h => h ≤ G
  | _ => True

theorem tick_peak_bound (P : Params) {G y : Int} {s : State}
    (hs : PeakBound G s) (hy : y ≤ G) : PeakBound G (tick P s y) := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j =>
    by_cases he : y = P.E
    · simp [tick, he, PeakBound]; omega
    · simp [tick, he, PeakBound]
  | active j h =>
    by_cases he : y = h - P.d
    · by_cases hr : h - P.d < P.E ∧ j < P.K <;> simp [tick, he, hr, PeakBound]
    · simp [tick, he, PeakBound]
      change h ≤ G at hs
      omega
  | disabled j => simp [tick, PeakBound]

theorem run_peak_bound (P : Params) {G : Int} {s : State} {ys : List Int}
    (hs : PeakBound G s) (hy : ∀ y ∈ ys, y ≤ G) :
    PeakBound G (runTicks P s ys) := by
  induction ys generalizing s with
  | nil => exact hs
  | cons y ys ih =>
    exact ih (tick_peak_bound P hs (hy y (by simp)))
      (fun z hz => hy z (by simp [hz]))

theorem exit_peak_bounds (P : Params) {G p : Int} {s : State} {ys : List Int}
    (valid : ValidAt P p s) (bound : PeakBound G s)
    (units : UnitWalkFrom p ys) (hy : ∀ y ∈ ys, y ≤ G) :
    ∀ h ∈ exitPeaks P s ys, P.E ≤ h ∧ h ≤ G := by
  induction ys generalizing p s with
  | nil => simp [exitPeaks]
  | cons y ys ih =>
    have vt := tick_valid P valid units.1
    have bt := tick_peak_bound P bound (hy y (by simp))
    have iht := ih vt bt units.2 (fun z hz => hy z (by simp [hz]))
    cases hp : stopPeak P s y with
    | none => simpa [exitPeaks, hp] using iht
    | some h =>
      have hh : P.E ≤ h ∧ h ≤ G := by
        obtain ⟨ctl, R⟩ := s
        cases ctl with
        | waiting j => simp [stopPeak] at hp
        | disabled j => simp [stopPeak] at hp
        | active j f =>
          by_cases he : y = f - P.d
          · simp [stopPeak, he] at hp
            subst h
            exact ⟨valid.2.2.1, bound⟩
          · simp [stopPeak, he] at hp
      simpa [exitPeaks, hp, hh] using
        (show ∀ a ∈ h :: exitPeaks P (tick P s y) ys, P.E ≤ a ∧ a ≤ G from
          fun a ha => by
            rcases List.mem_cons.mp ha with ha | ha
            · simpa [ha] using hh
            · exact iht a ha)

theorem gains_map_below (P : Params) (r : Int → Int) (hs : List Int)
    (hr : ∀ h ∈ hs, r h ≤ h) : gains P (hs.map r) ≤ gains P hs := by
  induction hs with
  | nil => exact Int.le_refl _
  | cons h hs ih =>
    have hh := hr h (by simp)
    have ht := ih (fun x hx => hr x (by simp [hx]))
    simp only [List.map_cons, gains]
    apply Int.add_le_add
    · omega
    · exact ht

theorem gains_map_above (P : Params) (r : Int → Int) (hs : List Int)
    (hr : ∀ h ∈ hs, h ≤ r h) : gains P hs ≤ gains P (hs.map r) := by
  induction hs with
  | nil => exact Int.le_refl _
  | cons h hs ih =>
    have hh := hr h (by simp)
    have ht := ih (fun x hx => hr x (by simp [hx]))
    simp only [List.map_cons, gains]
    apply Int.add_le_add
    · omega
    · exact ht

end Ohlc
