import Ohlc.Accounting

set_option autoImplicit false

namespace Ohlc

def upTicks (p : Int) : Nat → List Int
  | 0 => []
  | n + 1 => (p + 1) :: upTicks (p + 1) n

def downTicks (p : Int) : Nat → List Int
  | 0 => []
  | n + 1 => (p - 1) :: downTicks (p - 1) n

theorem up_units (p : Int) (n : Nat) : UnitWalkFrom p (upTicks p n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih => exact ⟨Or.inl rfl, ih (p + 1)⟩

theorem down_units (p : Int) (n : Nat) : UnitWalkFrom p (downTicks p n) := by
  induction n generalizing p with
  | zero => trivial
  | succ n ih => exact ⟨Or.inr rfl, ih (p - 1)⟩

theorem up_end (p : Int) (n : Nat) : endPrice p (upTicks p n) = p + n := by
  induction n generalizing p with
  | zero => simp [upTicks, endPrice]
  | succ n ih => simp only [upTicks, endPrice, ih]; omega

theorem down_end (p : Int) (n : Nat) : endPrice p (downTicks p n) = p - n := by
  induction n generalizing p with
  | zero => simp [downTicks, endPrice]
  | succ n ih => simp only [downTicks, endPrice, ih]; omega

theorem up_bounds (p : Int) (n : Nat) :
    ∀ y ∈ upTicks p n, p < y ∧ y ≤ p + n := by
  induction n generalizing p with
  | zero => simp [upTicks]
  | succ n ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y; omega
    · have hh := ih (p + 1) y hy
      omega

theorem down_bounds (p : Int) (n : Nat) :
    ∀ y ∈ downTicks p n, p - n ≤ y ∧ y < p := by
  induction n generalizing p with
  | zero => simp [downTicks]
  | succ n ih =>
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · subst y; omega
    · have hh := ih (p - 1) y hy
      omega

/-- The starting point is excluded. Equal endpoints contribute no tick. -/
def leg (p q : Int) : List Int :=
  if p ≤ q then upTicks p (q - p).toNat else downTicks p (p - q).toNat

theorem leg_units (p q : Int) : UnitWalkFrom p (leg p q) := by
  unfold leg
  split
  · exact up_units .. 
  · exact down_units ..

theorem leg_end (p q : Int) : endPrice p (leg p q) = q := by
  unfold leg
  split
  · rw [up_end]; omega
  · rw [down_end]; omega

theorem leg_bounds (p q : Int) :
    ∀ y ∈ leg p q, min p q ≤ y ∧ y ≤ max p q := by
  intro y hy
  unfold leg at hy
  split at hy
  · have hh := up_bounds p (q - p).toNat y hy
    omega
  · have hh := down_bounds p (p - q).toNat y hy
    omega

theorem end_mem (p : Int) (xs : List Int) : endPrice p xs ∈ p :: xs := by
  induction xs generalizing p with
  | nil => exact List.mem_cons_self
  | cons y ys ih =>
    exact List.mem_cons_of_mem p (ih y)

theorem leg_target_mem (p q : Int) : q ∈ p :: leg p q := by
  have h := end_mem p (leg p q)
  rw [leg_end] at h
  exact h

theorem end_append (p : Int) (xs ys : List Int) :
    endPrice p (xs ++ ys) = endPrice (endPrice p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons y xs ih => exact ih y

theorem units_append (p : Int) (xs ys : List Int) :
    UnitWalkFrom p (xs ++ ys) ↔
      UnitWalkFrom p xs ∧ UnitWalkFrom (endPrice p xs) ys := by
  induction xs generalizing p with
  | nil => simp [UnitWalkFrom, endPrice]
  | cons y xs ih =>
    simp only [List.cons_append, UnitWalkFrom, endPrice, ih]
    exact and_assoc.symm

def waypoints (p : Int) : List Int → List Int
  | [] => []
  | q :: qs => leg p q ++ waypoints q qs

theorem waypoints_units (p : Int) (qs : List Int) :
    UnitWalkFrom p (waypoints p qs) := by
  induction qs generalizing p with
  | nil => trivial
  | cons q qs ih =>
    apply (units_append ..).mpr
    exact ⟨leg_units p q, by simpa [leg_end] using ih q⟩

def lastWaypoint (p : Int) : List Int → Int
  | [] => p
  | q :: qs => lastWaypoint q qs

theorem waypoints_end (p : Int) (qs : List Int) :
    endPrice p (waypoints p qs) = lastWaypoint p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [waypoints, end_append, leg_end, lastWaypoint, ih]

theorem waypoints_bounds (p L H : Int) (qs : List Int)
    (hp : L ≤ p ∧ p ≤ H) (hq : ∀ q ∈ qs, L ≤ q ∧ q ≤ H) :
    ∀ y ∈ p :: waypoints p qs, L ≤ y ∧ y ≤ H := by
  induction qs generalizing p with
  | nil => simpa [waypoints] using hp
  | cons q qs ih =>
    have hqq := hq q (by simp)
    intro y hy
    rcases List.mem_cons.mp hy with hy | hy
    · simpa [hy] using hp
    · rcases List.mem_append.mp hy with hy | hy
      · have hh := leg_bounds p q y hy
        omega
      · exact ih q hqq (fun z hz => hq z (by simp [hz])) y
          (List.mem_cons_of_mem q hy)

theorem waypoint_visited (p : Int) (qs : List Int) :
    ∀ q ∈ qs, q ∈ p :: waypoints p qs := by
  induction qs generalizing p with
  | nil => simp
  | cons a qs ih =>
    intro q hq
    have visit : a ∈ p :: leg p a := leg_target_mem p a
    rcases List.mem_cons.mp hq with hq | hq
    · subst q
      rcases List.mem_cons.mp visit with visit | visit
      · exact List.mem_cons.mpr (Or.inl visit)
      · exact List.mem_cons_of_mem p (List.mem_append_left _ visit)
    · have hx := ih a q hq
      rcases List.mem_cons.mp hx with hx | hx
      · subst q
        rcases List.mem_cons.mp visit with visit | visit
        · exact List.mem_cons.mpr (Or.inl visit)
        · exact List.mem_cons_of_mem p (List.mem_append_left _ visit)
      · exact List.mem_cons_of_mem p (List.mem_append_right _ hx)

def canonicalCandlePath (b : Candle) : CandlePath b where
  ticks := waypoints b.O [b.L, b.H, b.C]
  units := waypoints_units ..
  bounds := waypoints_bounds b.O b.L b.H [b.L,b.H,b.C] b.open_bounds
    (by
      have hLH : b.L ≤ b.H := Int.le_trans b.open_bounds.1 b.open_bounds.2
      intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact ⟨Int.le_refl _, hLH⟩
      · exact ⟨hLH, Int.le_refl _⟩
      · exact b.close_bounds)
  low_hit := waypoint_visited b.O _ b.L (by simp)
  high_hit := waypoint_visited b.O _ b.H (by simp)
  closes := by simp [waypoints_end, lastWaypoint]

end Ohlc
