import Ohlc.BinaryEncoding

set_option autoImplicit false

namespace Ohlc
namespace Tropical

/-- Unit arithmetic charge: one integer addition or comparison when both are finite. -/
def scalarWork : Weight → Weight → Nat
  | .finite _,.finite _ => 1
  | _,_ => 0

theorem scalar_work_bound (a b : Weight) : scalarWork a b≤1 := by
  cases a <;> cases b <;> simp [scalarWork]

structure DotResult where
  value : Weight
  operations : Nat

def measuredDot {α : Type} : List α → (α → Weight) → (α → Weight) → DotResult
  | [],_,_ => ⟨.infinity,0⟩
  | x::xs,f,g =>
      let rest := measuredDot xs f g
      let term := times (f x) (g x)
      ⟨choose term rest.value,
        scalarWork (f x) (g x)+rest.operations+scalarWork term rest.value⟩

theorem measured_dot_value {α : Type} (xs : List α) (f g : α → Weight) :
    (measuredDot xs f g).value=aggregate xs (fun x => times (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change choose (times (f x) (g x)) (measuredDot xs f g).value=_
    rw [ih]
    rfl

theorem measured_dot_bound {α : Type} (xs : List α) (f g : α → Weight) :
    (measuredDot xs f g).operations≤2*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    have first := scalar_work_bound (f x) (g x)
    have second := scalar_work_bound (times (f x) (g x)) (measuredDot xs f g).value
    change scalarWork (f x) (g x)+(measuredDot xs f g).operations+
      scalarWork (times (f x) (g x)) (measuredDot xs f g).value≤2*(xs.length+1)
    omega

def natSum {α : Type} : List α → (α → Nat) → Nat
  | [],_ => 0
  | x::xs,f => f x+natSum xs f

theorem nat_sum_bound {α : Type} (xs : List α) (f : α → Nat) (bound : Nat)
    (hf : ∀ x∈xs, f x≤bound) : natSum xs f≤xs.length*bound := by
  induction xs with
  | nil => simp [natSum]
  | cons x xs ih =>
    have hx := hf x List.mem_cons_self
    have ht := ih (fun y hy => hf y (List.mem_cons_of_mem x hy))
    simp only [natSum,List.length_cons,Nat.succ_mul]
    omega

/-- Cost semantics for the dense loop; this is not a machine-instruction/bit-cost model. -/
def denseOperations {n : Nat} (A B : Dense n) : Nat :=
  natSum (List.finRange n) (fun i =>
    natSum (List.finRange n) (fun j =>
      (measuredDot (List.finRange n) (entries A i) (fun k => entries B k j)).operations))

theorem dense_operations_bound {n : Nat} (A B : Dense n) :
    denseOperations A B≤n*(n*(2*n)) := by
  have inner : ∀ i : Fin n,
      natSum (List.finRange n) (fun j =>
        (measuredDot (List.finRange n) (entries A i) (fun k => entries B k j)).operations)
        ≤n*(2*n) := by
    intro i
    have h := nat_sum_bound (List.finRange n)
      (fun j => (measuredDot (List.finRange n) (entries A i) (fun k => entries B k j)).operations)
      (2*n) (by
        intro j hj
        simpa only [List.length_finRange] using
          measured_dot_bound (List.finRange n) (entries A i) (fun k => entries B k j))
    simpa only [List.length_finRange] using h
  have outer := nat_sum_bound (List.finRange n) _ (n*(2*n)) (fun i hi => inner i)
  simpa only [denseOperations,List.length_finRange] using outer

theorem measured_dense_entry {n : Nat} (A B : Dense n) (i j : Fin n) :
    (measuredDot (List.finRange n) (entries A i) (fun k => entries B k j)).value =
      entries (denseProduct A B) i j := by
  rw [entries_product]
  exact measured_dot_value ..

/-- Ghost arithmetic cost follows exactly the binary routine's matrix-product decisions. -/
def binaryOperations {n : Nat} (A : Dense n) (t : Nat) : Nat :=
  if _h : t=0 then 0 else
    let half := (binaryPower A (t/2)).matrix
    let square := denseProduct half half
    binaryOperations A (t/2)+denseOperations half half+
      if t%2=0 then 0 else denseOperations square A
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binary_operations_per_product {n : Nat} (A : Dense n) (t : Nat) :
    binaryOperations A t≤(n*(n*(2*n)))*(binaryPower A t).products := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t
      rw [binaryOperations,dif_pos rfl,binaryPower,dif_pos rfl]
      exact Nat.le_refl 0
    · have hs : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have old := ih (t/2) hs
      have square := dense_operations_bound (binaryPower A (t/2)).matrix
        (binaryPower A (t/2)).matrix
      have extra := dense_operations_bound
        (denseProduct (binaryPower A (t/2)).matrix (binaryPower A (t/2)).matrix) A
      have ep : (binaryPower A t).products =
          (binaryPower A (t/2)).products + (if t%2=0 then 1 else 2) := by
        rw [binaryPower,dif_neg h0]
        dsimp only
        split <;> rfl
      rw [binaryOperations,dif_neg h0,ep]
      dsimp only
      by_cases he : t%2=0
      · simp only [if_pos he, Nat.add_zero]
        change binaryOperations A (t/2)+
          denseOperations (binaryPower A (t/2)).matrix (binaryPower A (t/2)).matrix
          ≤(n*(n*(2*n)))*((binaryPower A (t/2)).products+1)
        rw [Nat.mul_add,Nat.mul_one]
        omega
      · simp only [if_neg he]
        change binaryOperations A (t/2)+
          denseOperations (binaryPower A (t/2)).matrix (binaryPower A (t/2)).matrix+
          denseOperations (denseProduct (binaryPower A (t/2)).matrix (binaryPower A (t/2)).matrix) A
          ≤(n*(n*(2*n)))*((binaryPower A (t/2)).products+2)
        rw [Nat.mul_add]
        have twice : (n*(n*(2*n)))*2=n*(n*(2*n))+n*(n*(2*n)) := by omega
        rw [twice]
        omega

theorem binary_operations_input_length {n : Nat} (A : Dense n) (bs : List Bool) :
    binaryOperations A (decodeDigits bs)≤(n*(n*(2*n)))*(2*bs.length) := by
  exact Nat.le_trans (binary_operations_per_product A (decodeDigits bs))
    (Nat.mul_le_mul_left _ (binary_count_input_length A bs))

end Tropical
end Ohlc
