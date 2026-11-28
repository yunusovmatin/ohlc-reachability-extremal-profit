import Std

set_option autoImplicit false

namespace Ohlc

structure Params where
  E : Int
  d : Int
  K : Nat
  distance_pos : 0 < d
  quota_pos : 0 < K

inductive Control where
  | waiting (entries : Nat)
  | active (entries : Nat) (peak : Int)
  | disabled (entries : Nat)
  deriving DecidableEq, Repr

def Control.entries : Control → Nat
  | .waiting j | .active j _ | .disabled j => j

def Control.peak : Control → Option Int
  | .active _ h => some h
  | _ => none

def Control.isActive : Control → Bool
  | .active _ _ => true
  | _ => false

structure State where
  control : Control
  cash : Int
  deriving DecidableEq, Repr

def initial : State := ⟨.waiting 0, 0⟩

def UnitStep (p q : Int) : Prop := q = p + 1 ∨ q = p - 1

def UnitWalkFrom : Int → List Int → Prop
  | _, [] => True
  | p, q :: qs => UnitStep p q ∧ UnitWalkFrom q qs

def endPrice : Int → List Int → Int
  | p, [] => p
  | _, q :: qs => endPrice q qs

structure Candle where
  O : Int
  H : Int
  L : Int
  C : Int
  open_bounds : L ≤ O ∧ O ≤ H
  close_bounds : L ≤ C ∧ C ≤ H

/-- Opening is already processed; ticks contains only subsequent unit moves. -/
structure CandlePath (b : Candle) where
  ticks : List Int
  units : UnitWalkFrom b.O ticks
  bounds : ∀ p ∈ b.O :: ticks, b.L ≤ p ∧ p ≤ b.H
  low_hit : b.L ∈ b.O :: ticks
  high_hit : b.H ∈ b.O :: ticks
  closes : endPrice b.O ticks = b.C

def tick (P : Params) (s : State) (y : Int) : State :=
  match s.control with
  | .waiting j =>
      if y = P.E then ⟨.active (j + 1) P.E, s.cash⟩ else s
  | .active j h =>
      if y = h - P.d then
        ⟨if y < P.E ∧ j < P.K then .waiting j else .disabled j,
          s.cash + (h - P.d - P.E)⟩
      else ⟨.active j (max h y), s.cash⟩
  | .disabled _ => s

def runTicks (P : Params) : State → List Int → State
  | s, [] => s
  | s, y :: ys => runTicks P (tick P s y) ys

def marked (P : Params) (close : Int) (s : State) : Int :=
  s.cash + if s.control.isActive then close - P.E else 0

def ValidAt (P : Params) (p : Int) (s : State) : Prop :=
  match s.control with
  | .waiting j => j < P.K ∧ p < P.E
  | .active j h =>
      1 ≤ j ∧ j ≤ P.K ∧ P.E ≤ h ∧ p ≤ h ∧ h - P.d < p
  | .disabled j => 1 ≤ j ∧ j ≤ P.K

theorem initial_valid (P : Params) {O : Int} (hO : O < P.E) :
    ValidAt P O initial := by
  exact ⟨P.quota_pos, hO⟩

theorem initial_open_processed (P : Params) {O : Int} (hO : O < P.E) :
    tick P initial O = initial := by
  simp [tick, initial, show O ≠ P.E by omega]

theorem mandatory_entry (P : Params) (j : Nat) (R : Int) :
    tick P ⟨.waiting j, R⟩ P.E = ⟨.active (j + 1) P.E, R⟩ := by
  simp [tick]

theorem waiting_nonentry (P : Params) (j : Nat) (R y : Int) (hy : y ≠ P.E) :
    tick P ⟨.waiting j, R⟩ y = ⟨.waiting j, R⟩ := by
  simp [tick, hy]

theorem exact_stop_fill (P : Params) (j : Nat) (h R : Int) :
    tick P ⟨.active j h, R⟩ (h - P.d) =
      ⟨if h - P.d < P.E ∧ j < P.K then .waiting j else .disabled j,
        R + h - P.d - P.E⟩ := by
  have heq : R + (h - P.d - P.E) = R + h - P.d - P.E := by omega
  simp [tick, heq]

theorem disabled_absorbs (P : Params) (j : Nat) (R y : Int) :
    tick P ⟨.disabled j, R⟩ y = ⟨.disabled j, R⟩ := by rfl

theorem no_stop_peak_update (P : Params) (j : Nat) (h R y : Int)
    (hy : y ≠ h - P.d) :
    tick P ⟨.active j h, R⟩ y = ⟨.active j (max h y), R⟩ := by
  simp [tick, hy]

theorem quota_exit_disables (P : Params) (h R : Int) :
    (tick P ⟨.active P.K h, R⟩ (h - P.d)).control = .disabled P.K := by
  simp [tick]

theorem nonlosing_exit_disables (P : Params) (j : Nat) (h R : Int)
    (hn : P.E ≤ h - P.d) :
    (tick P ⟨.active j h, R⟩ (h - P.d)).control = .disabled j := by
  simp [tick, show ¬ h - P.d < P.E by omega]

theorem losing_exit_rearms (P : Params) (j : Nat) (h R : Int)
    (hl : h - P.d < P.E) (hj : j < P.K) :
    (tick P ⟨.active j h, R⟩ (h - P.d)).control = .waiting j := by
  simp [tick, hl, hj]

theorem tick_valid (P : Params) {p q : Int} {s : State}
    (hs : ValidAt P p s) (hu : UnitStep p q) :
    ValidAt P q (tick P s q) := by
  obtain ⟨ctl, R⟩ := s
  cases ctl with
  | waiting j =>
    simp only [ValidAt] at hs
    by_cases hq : q = P.E
    · simp [tick, hq, ValidAt]
      have hd := P.distance_pos
      omega
    · simp [tick, hq, ValidAt]
      rcases hu with hu | hu <;> omega
  | active j h =>
    simp only [ValidAt] at hs
    by_cases hq : q = h - P.d
    · simp only [tick, hq]
      by_cases he : h - P.d < P.E ∧ j < P.K
      · simp [he, ValidAt]
      · simp [he, ValidAt]
        exact ⟨hs.1, hs.2.1⟩
    · simp only [tick, hq, if_false, ValidAt]
      have hd := P.distance_pos
      rcases hu with hu | hu <;> omega
  | disabled j => exact hs

theorem run_valid (P : Params) {p : Int} {s : State} {ys : List Int}
    (hs : ValidAt P p s) (hu : UnitWalkFrom p ys) :
    ValidAt P (endPrice p ys) (runTicks P s ys) := by
  induction ys generalizing p s with
  | nil => exact hs
  | cons y ys ih =>
    exact ih (tick_valid P hs hu.1) hu.2

def CandleStep (P : Params) (b : Candle) (s t : State) : Prop :=
  ∃ path : CandlePath b, runTicks P s path.ticks = t

theorem candle_valid (P : Params) (b : Candle) {s t : State}
    (hs : ValidAt P b.O s) (step : CandleStep P b s t) :
    ValidAt P b.C t := by
  obtain ⟨path, rfl⟩ := step
  have h := run_valid P hs path.units
  simpa [path.closes] using h

/-- Gapless composition joins full states without another opening tick. -/
inductive HorizonRun (P : Params) :
    Int → State → List Candle → Int → State → Prop where
  | nil (p : Int) (s : State) : HorizonRun P p s [] p s
  | cons {p s b bs q t} (ho : b.O = p) (path : CandlePath b)
      (tail : HorizonRun P b.C (runTicks P s path.ticks) bs q t) :
      HorizonRun P p s (b :: bs) q t

theorem horizon_valid (P : Params) {p q : Int} {s t : State} {bars : List Candle}
    (run : HorizonRun P p s bars q t) (hs : ValidAt P p s) :
    ValidAt P q t := by
  induction run with
  | nil => exact hs
  | cons ho path tail ih =>
    apply ih
    exact candle_valid P _ (by simpa only [ho] using hs) ⟨path, rfl⟩

theorem run_append (P : Params) (s : State) (xs ys : List Int) :
    runTicks P s (xs ++ ys) = runTicks P (runTicks P s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (tick P s x)

theorem disabled_run_absorbs (P : Params) (j : Nat) (R : Int) (ys : List Int) :
    runTicks P ⟨.disabled j, R⟩ ys = ⟨.disabled j, R⟩ := by
  induction ys with
  | nil => rfl
  | cons y ys ih => exact ih

theorem empty_ticks_identity (P : Params) (s : State) : runTicks P s [] = s := rfl

theorem inherited_high_does_not_reset (P : Params) (j : Nat) (h R H : Int)
    (hH : H < h) (safe : h - P.d < H) :
    tick P ⟨.active j h, R⟩ H = ⟨.active j h, R⟩ := by
  have hn : H ≠ h - P.d := by omega
  simp [tick, hn, show max h H = h by omega]

/-- Nonempty observations and the manuscript's strict initial-entry condition. -/
structure Instance where
  params : Params
  first : Candle
  rest : List Candle
  start_below_entry : first.O < params.E

def Instance.bars (I : Instance) : List Candle := I.first :: I.rest

/-- Gaplessness is enforced by the run's common endpoints. -/
structure Execution (I : Instance) where
  finalPrice : Int
  terminal : State
  run : HorizonRun I.params I.first.O initial I.bars finalPrice terminal

def realisedProfit (I : Instance) (e : Execution I) : Int := e.terminal.cash
def markedProfit (I : Instance) (e : Execution I) : Int :=
  marked I.params e.finalPrice e.terminal
def EndsAtQuota (I : Instance) (e : Execution I) : Prop :=
  e.terminal.control = .disabled I.params.K

theorem execution_valid (I : Instance) (e : Execution I) :
    ValidAt I.params e.finalPrice e.terminal :=
  horizon_valid I.params e.run (initial_valid I.params I.start_below_entry)

end Ohlc
