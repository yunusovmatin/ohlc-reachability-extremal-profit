import Ohlc.TropicalWeight

set_option autoImplicit false

namespace Ohlc
namespace Tropical

def aggregate {α : Type} : List α → (α → Weight) → Weight
  | [],_ => .infinity
  | x::xs,f => choose (f x) (aggregate xs f)

theorem aggregate_congr {α : Type} (xs : List α) (f g : α → Weight)
    (eq : ∀ x∈xs, f x=g x) : aggregate xs f=aggregate xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [aggregate,eq x List.mem_cons_self,
      ih (fun y hy => eq y (List.mem_cons_of_mem x hy))]

theorem aggregate_infinity {α : Type} (xs : List α) :
    aggregate xs (fun _ => .infinity)=.infinity := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [aggregate,choose_infinity_left] using ih

theorem choose_interchange (a b c d : Weight) :
    choose (choose a b) (choose c d)=choose (choose a c) (choose b d) := by
  rw [choose_assoc,← choose_assoc b c d,choose_comm b c,choose_assoc c b d,
    ← choose_assoc a c (choose b d)]

theorem aggregate_choose {α : Type} (xs : List α) (f g : α → Weight) :
    aggregate xs (fun x => choose (f x) (g x))=choose (aggregate xs f) (aggregate xs g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [aggregate,ih]
    exact choose_interchange ..

theorem aggregate_times_left {α : Type} (xs : List α) (f : α → Weight) (a : Weight) :
    times a (aggregate xs f)=aggregate xs (fun x => times a (f x)) := by
  induction xs with
  | nil => exact times_infinity_right a
  | cons x xs ih => simp only [aggregate,times_choose_left,ih]

theorem aggregate_times_right {α : Type} (xs : List α) (f : α → Weight) (a : Weight) :
    times (aggregate xs f) a=aggregate xs (fun x => times (f x) a) := by
  induction xs with
  | nil => exact times_infinity_left a
  | cons x xs ih => simp only [aggregate,times_choose_right,ih]

theorem aggregate_swap {α β : Type} (xs : List α) (ys : List β) (f : α → β → Weight) :
    aggregate xs (fun x => aggregate ys (f x)) =
      aggregate ys (fun y => aggregate xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (aggregate_infinity ys).symm
  | cons x xs ih =>
    simp only [aggregate]
    rw [ih,← aggregate_choose]

theorem aggregate_selected {α : Type} [DecidableEq α] (xs : List α) (i : α) (w : Weight) :
    aggregate xs (fun k => if k=i then w else .infinity) =
      if i∈xs then w else .infinity := by
  induction xs with
  | nil => simp [aggregate]
  | cons k ks ih =>
    by_cases hk : k=i
    · subst k
      simp only [aggregate,ih,List.mem_cons_self,if_true]
      by_cases hm : i∈ks <;> simp [hm,choose_idempotent,choose_infinity_right]
    · simp only [aggregate,if_neg hk,ih,choose_infinity_left]
      by_cases hm : i∈ks <;> simp [List.mem_cons,Ne.symm hk,hm]

def Matrix (n : Nat) := Fin n → Fin n → Weight

def identity (n : Nat) : Matrix n := fun i j => if i=j then .finite 0 else .infinity

def product {n : Nat} (A B : Matrix n) : Matrix n :=
  fun i j => aggregate (List.finRange n) (fun k => times (A i k) (B k j))

theorem fin_range_complete {n : Nat} (i : Fin n) : i∈List.finRange n := by
  exact List.mem_ofFn.mpr ⟨i,rfl⟩

theorem product_assoc {n : Nat} (A B C : Matrix n) :
    product (product A B) C=product A (product B C) := by
  funext i j
  simp only [product]
  calc
    aggregate (List.finRange n)
      (fun k => times (aggregate (List.finRange n) (fun l => times (A i l) (B l k))) (C k j))
      = aggregate (List.finRange n)
        (fun k => aggregate (List.finRange n) (fun l => times (times (A i l) (B l k)) (C k j))) := by
          apply aggregate_congr
          intro k hk
          exact aggregate_times_right ..
    _ = aggregate (List.finRange n)
        (fun l => aggregate (List.finRange n) (fun k => times (times (A i l) (B l k)) (C k j))) :=
      aggregate_swap ..
    _ = aggregate (List.finRange n)
        (fun l => aggregate (List.finRange n) (fun k => times (A i l) (times (B l k) (C k j)))) := by
          apply aggregate_congr
          intro l hl
          apply aggregate_congr
          intro k hk
          exact times_assoc ..
    _ = aggregate (List.finRange n)
        (fun l => times (A i l) (aggregate (List.finRange n) (fun k => times (B l k) (C k j)))) := by
          apply aggregate_congr
          intro l hl
          exact (aggregate_times_left ..).symm

theorem product_identity_left {n : Nat} (A : Matrix n) : product (identity n) A=A := by
  funext i j
  have eq : (fun k => times (identity n i k) (A k j)) =
      (fun k => if k=i then A i j else .infinity) := by
    funext k
    by_cases hk : k=i
    · subst k; simp [identity,times_unit_left]
    · simp [identity,Ne.symm hk,hk,times_infinity_left]
  change aggregate (List.finRange n) _=A i j
  rw [eq,aggregate_selected,if_pos (fin_range_complete i)]

theorem product_identity_right {n : Nat} (A : Matrix n) : product A (identity n)=A := by
  funext i j
  have eq : (fun k => times (A i k) (identity n k j)) =
      (fun k => if k=j then A i j else .infinity) := by
    funext k
    by_cases hk : k=j
    · subst k; simp [identity,times_unit_right]
    · simp [identity,hk,times_infinity_right]
  change aggregate (List.finRange n) _=A i j
  rw [eq,aggregate_selected,if_pos (fin_range_complete j)]

def negateMatrix {n : Nat} (A : Matrix n) : Matrix n := fun i j => negate (A i j)
def maxProduct {n : Nat} (A B : Matrix n) : Matrix n :=
  negateMatrix (product (negateMatrix A) (negateMatrix B))

theorem negate_matrix_involution {n : Nat} (A : Matrix n) :
    negateMatrix (negateMatrix A)=A := by
  funext i j
  exact negate_involution _

theorem max_product_assoc {n : Nat} (A B C : Matrix n) :
    maxProduct (maxProduct A B) C=maxProduct A (maxProduct B C) := by
  simp only [maxProduct,negate_matrix_involution,product_assoc]

theorem negate_identity (n : Nat) : negateMatrix (identity n)=identity n := by
  funext i j
  by_cases he : i=j <;> simp [negateMatrix,identity,he,negate]

theorem max_product_identity_left {n : Nat} (A : Matrix n) : maxProduct (identity n) A=A := by
  simp only [maxProduct,negate_identity,product_identity_left,negate_matrix_involution]

theorem max_product_identity_right {n : Nat} (A : Matrix n) : maxProduct A (identity n)=A := by
  simp only [maxProduct,negate_identity,product_identity_right,negate_matrix_involution]

end Tropical
end Ohlc
