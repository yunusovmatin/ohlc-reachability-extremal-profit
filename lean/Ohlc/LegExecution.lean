import Ohlc.Interpolation

set_option autoImplicit false

namespace Ohlc

theorem exits_append (P : Params) (s : State) (xs ys : List Int) :
    exitPeaks P s (xs ++ ys) =
      exitPeaks P s xs ++ exitPeaks P (runTicks P s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, exitPeaks, runTicks]
    cases hp : stopPeak P s x with
    | none => simp only [ih]
    | some h => simp only [ih, List.cons_append]

/-- Exact control and ordered stops, uniformly over the input cash register. -/
def Effect (P : Params) (c : Control) (xs : List Int) (out : Control)
    (stops : List Int) : Prop :=
  ∀ R : Int, (runTicks P ⟨c,R⟩ xs).control = out ∧
    exitPeaks P ⟨c,R⟩ xs = stops

theorem effect_nil (P : Params) (c : Control) : Effect P c [] c [] := by
  intro R; exact ⟨rfl,rfl⟩

theorem state_of_control {s : State} {c : Control} (hc : s.control = c) :
    s = ⟨c,s.cash⟩ := by cases s; simp_all

theorem effect_append (P : Params) {c m out : Control} {xs ys a b : List Int}
    (hx : Effect P c xs m a) (hy : Effect P m ys out b) :
    Effect P c (xs ++ ys) out (a ++ b) := by
  intro R
  have h1 := hx R
  have h2 := hy (runTicks P ⟨c,R⟩ xs).cash
  have eq := state_of_control h1.1
  constructor
  · rw [run_append, eq]; exact h2.1
  · rw [exits_append, eq, h1.2, h2.2]

theorem up_active (P : Params) (p : Int) (n j : Nat) (h R : Int)
    (hp : p ≤ h) (safe : h - P.d < p) :
    runTicks P ⟨.active j h,R⟩ (upTicks p n) =
      ⟨.active j (max h (p + n)),R⟩ ∧
    exitPeaks P ⟨.active j h,R⟩ (upTicks p n) = [] := by
  induction n generalizing p h with
  | zero =>
    simp [upTicks, runTicks, exitPeaks, show max h p = h by omega]
  | succ n ih =>
    have hn : p + 1 ≠ h - P.d := by omega
    have hd := P.distance_pos
    have hi := ih (p + 1) (max h (p + 1)) (by omega) (by omega)
    have he : max (max h (p + 1)) (p + 1 + n) = max h (p + (n + 1 : Nat)) := by
      omega
    simpa only [upTicks, runTicks, exitPeaks, tick, stopPeak, hn,
      if_false, he] using hi

theorem down_active_safe (P : Params) (p : Int) (n j : Nat) (h R : Int)
    (hp : p ≤ h) (safe : h - P.d < p - n) :
    runTicks P ⟨.active j h,R⟩ (downTicks p n) = ⟨.active j h,R⟩ ∧
    exitPeaks P ⟨.active j h,R⟩ (downTicks p n) = [] := by
  induction n generalizing p with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have hn : p - 1 ≠ h - P.d := by omega
    have hi := ih (p - 1) (by omega) (by omega)
    simpa only [downTicks, runTicks, exitPeaks, tick, stopPeak, hn,
      if_false, show max h (p - 1) = h by omega] using hi

def afterExit (P : Params) (j : Nat) (h : Int) : Control :=
  if h - P.d < P.E ∧ j < P.K then .waiting j else .disabled j

theorem down_active_stop (P : Params) (p : Int) (n j : Nat) (h R : Int)
    (hp : p ≤ h) (safe : h - P.d < p) (last : p - n = h - P.d) :
    runTicks P ⟨.active j h,R⟩ (downTicks p n) =
      ⟨afterExit P j h,R + (h - P.d - P.E)⟩ ∧
    exitPeaks P ⟨.active j h,R⟩ (downTicks p n) = [h] := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have he : p - 1 = h - P.d := by omega
      simp [downTicks, runTicks, exitPeaks, tick, stopPeak, he, afterExit]
    · have he : p - 1 ≠ h - P.d := by omega
      have hi := ih (p - 1) (by omega) (by omega) (by omega)
      simpa only [downTicks, runTicks, exitPeaks, tick, stopPeak, he,
        if_false, show max h (p - 1) = h by omega] using hi

theorem run_waiting_avoids_entry (P : Params) (j : Nat) (R : Int) (xs : List Int)
    (ha : ∀ y ∈ xs, y ≠ P.E) :
    runTicks P ⟨.waiting j,R⟩ xs = ⟨.waiting j,R⟩ ∧
    exitPeaks P ⟨.waiting j,R⟩ xs = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons y ys ih =>
    have he := ha y (by simp)
    have hi := ih (fun z hz => ha z (by simp [hz]))
    simpa only [runTicks, exitPeaks, stopPeak, tick, he, if_false] using hi

theorem up_waiting_entry (P : Params) (p : Int) (n j : Nat) (R : Int)
    (hp : p < P.E) (last : p + n = P.E) :
    runTicks P ⟨.waiting j,R⟩ (upTicks p n) = ⟨.active (j+1) P.E,R⟩ ∧
    exitPeaks P ⟨.waiting j,R⟩ (upTicks p n) = [] := by
  induction n generalizing p with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have he : p + 1 = P.E := by omega
      simp [upTicks, runTicks, exitPeaks, stopPeak, tick, he]
    · have he : p + 1 ≠ P.E := by omega
      have hi := ih (p + 1) (by omega) (by omega)
      simpa only [upTicks, runTicks, exitPeaks, stopPeak, tick, he, if_false] using hi

theorem leg_active_up (P : Params) (p q : Int) (j : Nat) (h : Int)
    (hp : p ≤ h) (safe : h - P.d < p) (up : p ≤ q) :
    Effect P (.active j h) (leg p q) (.active j (max h q)) [] := by
  intro R
  have hi := up_active P p (q-p).toNat j h R hp safe
  have eq : p + ((q-p).toNat : Int) = q := by omega
  simp only [leg, if_pos up, eq] at *
  exact ⟨congrArg State.control hi.1, hi.2⟩

theorem leg_active_safe_down (P : Params) (p q : Int) (j : Nat) (h : Int)
    (hp : p ≤ h) (safe : h - P.d < q) (dn : q ≤ p) :
    Effect P (.active j h) (leg p q) (.active j h) [] := by
  intro R
  by_cases he : p ≤ q
  · have eq : p = q := by omega
    subst q
    simp [leg, upTicks, runTicks, exitPeaks]
  · have hi := down_active_safe P p (p-q).toNat j h R hp (by omega)
    simp only [leg, if_neg he]
    exact ⟨congrArg State.control hi.1, hi.2⟩

theorem leg_active_stop (P : Params) (p : Int) (j : Nat) (h : Int)
    (hp : p ≤ h) (safe : h - P.d < p) :
    Effect P (.active j h) (leg p (h-P.d)) (afterExit P j h) [h] := by
  intro R
  have hn : ¬ p ≤ h - P.d := by omega
  have hi := down_active_stop P p (p-(h-P.d)).toNat j h R hp safe (by omega)
  simp only [leg, if_neg hn]
  exact ⟨congrArg State.control hi.1, hi.2⟩

theorem leg_waiting_below (P : Params) (p q : Int) (j : Nat)
    (hp : p < P.E) (hq : q < P.E) :
    Effect P (.waiting j) (leg p q) (.waiting j) [] := by
  intro R
  have hi := run_waiting_avoids_entry P j R (leg p q) (by
    intro y hy
    have hh := leg_bounds p q y hy
    omega)
  exact ⟨congrArg State.control hi.1,hi.2⟩

theorem leg_waiting_entry (P : Params) (p : Int) (j : Nat)
    (hp : p < P.E) :
    Effect P (.waiting j) (leg p P.E) (.active (j+1) P.E) [] := by
  intro R
  have hi := up_waiting_entry P p (P.E-p).toNat j R hp (by omega)
  simp only [leg, if_pos (show p ≤ P.E by omega)]
  exact ⟨congrArg State.control hi.1,hi.2⟩

theorem disabled_exits_empty (P : Params) (j : Nat) (R : Int) (xs : List Int) :
    exitPeaks P ⟨.disabled j,R⟩ xs = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem leg_disabled (P : Params) (p q : Int) (j : Nat) :
    Effect P (.disabled j) (leg p q) (.disabled j) [] := by
  intro R
  exact ⟨congrArg State.control (disabled_run_absorbs P j R _),
    disabled_exits_empty P j R _⟩

end Ohlc
