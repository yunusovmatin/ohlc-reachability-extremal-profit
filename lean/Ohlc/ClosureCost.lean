import Ohlc.ClosureAlgorithm
import Ohlc.TropicalCost

set_option autoImplicit false
namespace Ohlc
namespace Efficient
open Tropical

def insertCost {α : Type} (rank : α → Nat) (x : α) : List α → Nat
  | [] => 0
  | y::ys => 1+(if rank x≤rank y then 0 else insertCost rank x ys)

def sortCost {α : Type} (rank : α → Nat) : List α → Nat
  | [] => 0
  | x::xs => sortCost rank xs+insertCost rank x (sortRank rank xs)

theorem insert_cost_bound {α : Type} (rank : α → Nat) (x : α) (xs : List α) :
    insertCost rank x xs≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih => simp only [insertCost,List.length_cons]; split <;> omega

theorem sort_cost_bound {α : Type} (rank : α → Nat) (xs : List α) :
    sortCost rank xs≤xs.length*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have h := insert_cost_bound rank x (sortRank rank xs)
    rw [sort_length] at h
    simp only [sortCost,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

def rowCost {n : Nat} (A D : Dense n) (k i : Fin n) : Nat :=
  let dot := measuredDot (List.finRange n) (entries D i) (fun q => entries A q k)
  dot.operations+scalarWork (identity n i k) dot.value

theorem measured_row_value {n : Nat} (A D : Dense n) (k i : Fin n) :
    choose (identity n i k)
      (measuredDot (List.finRange n) (entries D i) (fun q => entries A q k)).value=columnValue A D k i := by
  rw [measured_dot_value]
  rfl

theorem row_cost_bound {n : Nat} (A D : Dense n) (k i : Fin n) : rowCost A D k i≤2*n+1 := by
  have dot := measured_dot_bound (List.finRange n) (entries D i) (fun q => entries A q k)
  have choice := scalar_work_bound (identity n i k)
    (measuredDot (List.finRange n) (entries D i) (fun q => entries A q k)).value
  simp only [List.length_finRange] at dot
  dsimp only [rowCost]
  omega

/-- Charge all n^2 output-position tests plus the n actual dot products and empty-path choices. -/
def fillCost {n : Nat} (A D : Dense n) (k : Fin n) : Nat :=
  n*n+natSum (List.finRange n) (rowCost A D k)

theorem fill_cost_bound {n : Nat} (A D : Dense n) (k : Fin n) :
    fillCost A D k≤n*n+n*(2*n+1) := by
  have h := nat_sum_bound (List.finRange n) (rowCost A D k) (2*n+1)
    (fun i _ => row_cost_bound A D k i)
  simp only [List.length_finRange] at h
  unfold fillCost
  omega

def processCost {n : Nat} (A : Dense n) : List (Fin n) → Dense n → Nat
  | [],_ => 0
  | k::ks,D => fillCost A D k+processCost A ks (fillColumn A D k)

theorem process_cost_bound {n : Nat} (A : Dense n) (xs : List (Fin n)) (D : Dense n) :
    processCost A xs D≤xs.length*(n*n+n*(2*n+1)) := by
  induction xs generalizing D with
  | nil => simp [processCost]
  | cons k ks ih =>
    have step := fill_cost_bound A D k
    have rest := ih (fillColumn A D k)
    simp only [processCost,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def closureCost {n : Nat} (A : Dense n) (rank : Fin n → Nat) : Nat :=
  sortCost rank (List.finRange n)+
    processCost A (sortRank rank (List.finRange n)) (tabulate (fun _ _ => .infinity))

theorem square_le_cube (n : Nat) : n*n≤n*(n*n) := by
  by_cases hz : n=0
  · subst n; exact Nat.le_refl _
  · have h := Nat.mul_le_mul_right (n*n) (show 1≤n by omega)
    simpa only [Nat.one_mul] using h

theorem closure_cost_cubic {n : Nat} (A : Dense n) (rank : Fin n → Nat) :
    closureCost A rank≤5*(n*(n*n)) := by
  have sort := sort_cost_bound rank (List.finRange n)
  have loop := process_cost_bound A (sortRank rank (List.finRange n)) (tabulate (fun _ _ => .infinity))
  simp only [List.length_finRange,sort_length] at sort loop
  have double : n*(n*(2*n))=2*(n*(n*n)) := by
    rw [Nat.mul_left_comm n 2 n,Nat.mul_left_comm n 2 (n*n)]
  simp only [Nat.mul_add,Nat.mul_one,double] at loop
  have bound := square_le_cube n
  unfold closureCost
  omega

/-- Live matrix-cell accounting: input A, current D, and materialised updated D.
    It counts matrix values rather than compiler stack bytes or cumulative allocations. -/
def processMatrixCells {n : Nat} (A : Dense n) : List (Fin n) → Dense n → Nat
  | [],_ => 2*(n*n)
  | k::ks,D => max (3*(n*n)) (processMatrixCells A ks (fillColumn A D k))

theorem process_matrix_storage {n : Nat} (A : Dense n) (xs : List (Fin n)) (D : Dense n) :
    processMatrixCells A xs D≤3*(n*n) := by
  induction xs generalizing D with
  | nil => change 2*(n*n)≤3*(n*n); omega
  | cons k ks ih =>
    change max (3*(n*n)) (processMatrixCells A ks (fillColumn A D k))≤3*(n*n)
    have h := ih (fillColumn A D k)
    omega

theorem max_closure_cost_cubic {n : Nat} (A : Dense n) (rank : Fin n → Nat) :
    closureCost A rank+n*n≤6*(n*(n*n)) := by
  have h := closure_cost_cubic A rank
  have b := square_le_cube n
  omega

end Efficient
end Ohlc
