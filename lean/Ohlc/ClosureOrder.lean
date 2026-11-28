import Ohlc.BridgeBounds

set_option autoImplicit false
namespace Ohlc
namespace Efficient

def insertRank {α : Type} (rank : α → Nat) (x : α) : List α → List α
  | [] => [x]
  | y::ys => if rank x≤rank y then x::y::ys else y::insertRank rank x ys

def sortRank {α : Type} (rank : α → Nat) : List α → List α
  | [] => []
  | x::xs => insertRank rank x (sortRank rank xs)

theorem insert_mem {α : Type} (rank : α → Nat) (x z : α) (xs : List α) :
    z∈insertRank rank x xs ↔ z=x ∨ z∈xs := by
  induction xs with
  | nil => simp [insertRank]
  | cons y ys ih =>
    simp only [insertRank]
    split
    · simp only [List.mem_cons]
    · simp only [List.mem_cons,ih,or_left_comm]

theorem sort_mem {α : Type} (rank : α → Nat) (x : α) (xs : List α) :
    x∈sortRank rank xs ↔ x∈xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [sortRank,insert_mem,ih,List.mem_cons]

theorem insert_length {α : Type} (rank : α → Nat) (x : α) (xs : List α) :
    (insertRank rank x xs).length=xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertRank]; split <;> simp [ih]

theorem sort_length {α : Type} (rank : α → Nat) (xs : List α) :
    (sortRank rank xs).length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortRank,insert_length,ih,List.length_cons]

theorem insert_sorted {α : Type} (rank : α → Nat) (x : α) (xs : List α)
    (sorted : xs.Pairwise (fun a b => rank a≤rank b)) :
    (insertRank rank x xs).Pairwise (fun a b => rank a≤rank b) := by
  induction xs with
  | nil => simp [insertRank]
  | cons y ys ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    simp only [insertRank]
    split
    · rename_i hxy
      apply List.pairwise_cons.mpr
      refine ⟨?_,sorted⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hxy
      · exact Nat.le_trans hxy (head z hz)
    · rename_i hxy
      apply List.pairwise_cons.mpr
      refine ⟨?_,ih tail⟩
      intro z hz
      rcases (insert_mem rank x z ys).mp hz with rfl | hz
      · omega
      · exact head z hz

theorem sort_sorted {α : Type} (rank : α → Nat) (xs : List α) :
    (sortRank rank xs).Pairwise (fun a b => rank a≤rank b) := by
  induction xs with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact insert_sorted rank x _ ih

end Efficient
end Ohlc
