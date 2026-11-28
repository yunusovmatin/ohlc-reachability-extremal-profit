import Ohlc.TropicalSemantics

set_option autoImplicit false

namespace Ohlc
namespace Tropical

theorem represents_unique (a b : Weight) (P : Int → Prop)
    (ha : Represents a P) (hb : Represents b P) : a=b := by
  cases a with
  | infinity =>
    cases b with
    | infinity => rfl
    | finite b => exact False.elim (ha b hb.1)
  | finite a =>
    cases b with
    | infinity => exact False.elim (hb a ha.1)
    | finite b =>
      have ab := ha.2 b hb.1
      have ba := hb.2 a ha.1
      have eq : a=b := by omega
      exact congrArg Weight.finite eq

theorem matrix_walk_append {n : Nat} (A : Matrix n)
    {i k j : Fin n} {s t : Nat} {x y : Int}
    (left : MatrixWalk A i s k x) (right : MatrixWalk A k t j y) :
    MatrixWalk A i (s+t) j (x+y) := by
  induction right with
  | nil => simpa only [Nat.add_zero,Int.add_zero] using left
  | @snoc k j t y w before edge ih =>
    have step := MatrixWalk.snoc ih edge
    simpa only [Nat.add_assoc,Int.add_assoc] using step

def Ranked {n : Nat} (A : Matrix n) (rank : Fin n → Nat) : Prop :=
  ∀ i j w, A i j=.finite w → rank i<rank j

theorem matrix_walk_rank {n : Nat} (A : Matrix n) (rank : Fin n → Nat)
    (ranked : Ranked A rank)
    {i j : Fin n} {t : Nat} {w : Int} (walk : MatrixWalk A i t j w) :
    rank i+t≤rank j := by
  induction walk with
  | nil => omega
  | @snoc k j t p w before edge ih =>
    have next := ranked k j w edge
    omega

theorem matrix_walk_length {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M)
    {i j : Fin n} {t : Nat} {w : Int} (walk : MatrixWalk A i t j w) : t≤M := by
  have h := matrix_walk_rank A rank ranked walk
  have b := bounded j
  omega

/-- A finite-length closure specification; no O(V^3) construction is claimed for it. -/
def boundedClosure {n : Nat} (A : Matrix n) (M : Nat) : Matrix n :=
  fun i j => aggregate (List.range (M+1)) (fun t => power A t i j)

theorem closure_represents {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M) (i j : Fin n) :
    Represents (boundedClosure A M i j) (fun z => ∃ t, MatrixWalk A i t j z) := by
  have repr := aggregate_represents (List.range (M+1)) (fun t => power A t i j)
    (fun t z => MatrixWalk A i t j z) (fun t ht => power_represents A t i j)
  apply represents_congr _ _ _ _ repr
  intro z
  rw [family_support_iff]
  constructor
  · intro h
    obtain ⟨t,ht,walk⟩ := h
    exact ⟨t,walk⟩
  · intro h
    obtain ⟨t,walk⟩ := h
    have bound := matrix_walk_length A rank M ranked bounded walk
    exact ⟨t,List.mem_range.mpr (by omega),walk⟩

theorem closure_idempotent {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M) :
    product (boundedClosure A M) (boundedClosure A M)=boundedClosure A M := by
  funext i j
  let P := fun i j z => ∃ t, MatrixWalk A i t j z
  have single : ∀ i j, Represents (boundedClosure A M i j) (P i j) :=
    closure_represents A rank M ranked bounded
  have combined := product_represents (boundedClosure A M) (boundedClosure A M) P P single single i j
  have same : Represents (product (boundedClosure A M) (boundedClosure A M) i j) (P i j) := by
    apply represents_congr _ _ _ _ combined
    intro z
    constructor
    · intro h
      obtain ⟨k,x,y,⟨s,left⟩,⟨t,right⟩,hz⟩ := h
      exact ⟨s+t,by rw [hz]; exact matrix_walk_append A left right⟩
    · intro h
      obtain ⟨t,walk⟩ := h
      exact ⟨j,z,0,⟨t,walk⟩,⟨0,.nil j⟩,by omega⟩
  exact represents_unique _ _ _ same (single i j)

theorem closure_infinity_iff {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M) (i j : Fin n) :
    boundedClosure A M i j=.infinity ↔ ¬ ∃ t w, MatrixWalk A i t j w := by
  have repr := closure_represents A rank M ranked bounded i j
  constructor
  · intro h
    rw [h] at repr
    intro he
    obtain ⟨t,w,walk⟩ := he
    exact repr w ⟨t,walk⟩
  · intro absent
    cases value : boundedClosure A M i j with
    | infinity => rfl
    | finite w =>
      rw [value] at repr
      obtain ⟨t,walk⟩ := repr.1
      exact False.elim (absent ⟨t,w,walk⟩)

theorem ranked_negate {n : Nat} (A : Matrix n) (rank : Fin n → Nat)
    (ranked : Ranked A rank) : Ranked (negateMatrix A) rank := by
  intro i j w edge
  cases orig : A i j with
  | infinity => simp [negateMatrix,orig,negate] at edge
  | finite v => exact ranked i j v orig

def maxBoundedClosure {n : Nat} (A : Matrix n) (M : Nat) : Matrix n :=
  negateMatrix (boundedClosure (negateMatrix A) M)

theorem max_closure_represents {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M) (i j : Fin n) :
    RepresentsMaximum (maxBoundedClosure A M i j) (fun z => ∃ t, MatrixWalk A i t j z) := by
  have repr := closure_represents (negateMatrix A) rank M (ranked_negate A rank ranked) bounded i j
  have converted : Represents (boundedClosure (negateMatrix A) M i j)
      (fun z => ∃ t, MatrixWalk A i t j (-z)) := by
    apply represents_congr _ _ _ _ repr
    intro z
    exact exists_congr (fun t => matrix_walk_negate_iff A i j t z)
  exact represents_negated _ _ converted

theorem max_closure_idempotent {n : Nat} (A : Matrix n) (rank : Fin n → Nat) (M : Nat)
    (ranked : Ranked A rank) (bounded : ∀ i, rank i≤M) :
    maxProduct (maxBoundedClosure A M) (maxBoundedClosure A M)=maxBoundedClosure A M := by
  have h := closure_idempotent (negateMatrix A) rank M (ranked_negate A rank ranked) bounded
  simp only [maxProduct,maxBoundedClosure,negate_matrix_involution,h]

end Tropical
end Ohlc
