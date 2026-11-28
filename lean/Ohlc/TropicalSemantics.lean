import Ohlc.TropicalPower

set_option autoImplicit false

namespace Ohlc
namespace Tropical

theorem represents_congr (w : Weight) (P Q : Int → Prop) (eq : ∀ z, P z ↔ Q z)
    (hp : Represents w P) : Represents w Q := by
  cases w with
  | infinity => exact fun z hz => hp z ((eq z).mpr hz)
  | finite v => exact ⟨(eq v).mp hp.1,fun z hz => hp.2 z ((eq z).mpr hz)⟩

def familySupport {α : Type} : List α → (α → Int → Prop) → Int → Prop
  | [],_,_ => False
  | x::xs,P,z => P x z ∨ familySupport xs P z

theorem family_support_iff {α : Type} (xs : List α) (P : α → Int → Prop) (z : Int) :
    familySupport xs P z ↔ ∃ x∈xs, P x z := by
  induction xs with
  | nil => simp [familySupport]
  | cons x xs ih =>
    constructor
    · intro h
      rcases h with hx | ht
      · exact ⟨x,List.mem_cons_self,hx⟩
      · obtain ⟨y,hy,hp⟩ := ih.mp ht
        exact ⟨y,List.mem_cons_of_mem x hy,hp⟩
    · intro h
      obtain ⟨y,hy,hp⟩ := h
      rcases List.mem_cons.mp hy with hy | hy
      · subst y; exact Or.inl hp
      · exact Or.inr (ih.mpr ⟨y,hy,hp⟩)

theorem aggregate_represents {α : Type} (xs : List α) (f : α → Weight)
    (P : α → Int → Prop) (repr : ∀ x∈xs, Represents (f x) (P x)) :
    Represents (aggregate xs f) (familySupport xs P) := by
  induction xs with
  | nil => intro z hz; exact hz
  | cons x xs ih =>
    exact represents_choose _ _ _ _ (repr x List.mem_cons_self)
      (ih (fun y hy => repr y (List.mem_cons_of_mem x hy)))

theorem weight_represents (w : Weight) : Represents w (fun z => w=.finite z) := by
  cases w with
  | infinity => intro z hz; contradiction
  | finite v =>
    refine ⟨rfl,?_⟩
    intro z hz
    have eq := Weight.finite.inj hz
    omega

theorem product_represents {n : Nat} (A B : Matrix n)
    (P Q : Fin n → Fin n → Int → Prop)
    (ha : ∀ i k, Represents (A i k) (P i k))
    (hb : ∀ k j, Represents (B k j) (Q k j)) (i j : Fin n) :
    Represents (product A B i j)
      (fun z => ∃ k x y, P i k x ∧ Q k j y ∧ z=x+y) := by
  have h := aggregate_represents (List.finRange n)
    (fun k => times (A i k) (B k j))
    (fun k z => ∃ x y, P i k x ∧ Q k j y ∧ z=x+y)
    (fun k hk => represents_times _ _ _ _ (ha i k) (hb k j))
  apply represents_congr _ _ _ _ h
  intro z
  rw [family_support_iff]
  constructor
  · intro h
    obtain ⟨k,hk,x,y,hx,hy,hz⟩ := h
    exact ⟨k,x,y,hx,hy,hz⟩
  · intro h
    obtain ⟨k,x,y,hx,hy,hz⟩ := h
    exact ⟨k,fin_range_complete k,x,y,hx,hy,hz⟩

/-- These are ordinary matrix arcs, not yet OHLC graph resource-one blocks. -/
inductive MatrixWalk {n : Nat} (A : Matrix n) : Fin n → Nat → Fin n → Int → Prop where
  | nil (i : Fin n) : MatrixWalk A i 0 i 0
  | snoc {i k j t p w} (before : MatrixWalk A i t k p) (edge : A k j=.finite w) :
      MatrixWalk A i (t+1) j (p+w)

theorem power_represents {n : Nat} (A : Matrix n) (t : Nat) (i j : Fin n) :
    Represents (power A t i j) (MatrixWalk A i t j) := by
  induction t generalizing i j with
  | zero =>
    by_cases he : i=j
    · subst j
      change Represents (identity n i i) _
      rw [identity,if_pos rfl]
      refine ⟨.nil i,?_⟩
      intro z hz
      cases hz
      exact Int.le_refl 0
    · change Represents (identity n i j) _
      rw [identity,if_neg he]
      intro z hz
      cases hz
      exact False.elim (he rfl)
  | succ t ih =>
    have h := product_represents (power A t) A
      (fun i k z => MatrixWalk A i t k z) (fun k j z => A k j=.finite z)
      ih (fun k j => weight_represents (A k j)) i j
    apply represents_congr _ _ _ _ h
    intro z
    constructor
    · intro h
      obtain ⟨k,x,y,hx,hy,hz⟩ := h
      rw [hz]
      exact .snoc hx hy
    · intro h
      cases h with
      | @snoc k j t p w before edge => exact ⟨k,p,w,before,edge,rfl⟩

theorem matrix_walk_negate {n : Nat} (A : Matrix n)
    {i j : Fin n} {t : Nat} {z : Int} (walk : MatrixWalk A i t j z) :
    MatrixWalk (negateMatrix A) i t j (-z) := by
  induction walk with
  | nil => exact .nil _
  | @snoc k j t p w before edge ih =>
    have ne : negateMatrix A k j=.finite (-w) := by
      simp only [negateMatrix,edge,negate]
    have step := MatrixWalk.snoc ih ne
    have eq : -p + -w= -(p+w) := by omega
    simpa only [eq] using step

theorem matrix_walk_negate_iff {n : Nat} (A : Matrix n)
    (i j : Fin n) (t : Nat) (z : Int) :
    MatrixWalk (negateMatrix A) i t j z ↔ MatrixWalk A i t j (-z) := by
  constructor
  · intro h
    have hh := matrix_walk_negate (negateMatrix A) h
    simpa only [negate_matrix_involution] using hh
  · intro h
    have hh := matrix_walk_negate A h
    simpa only [Int.neg_neg] using hh

def RepresentsMaximum (w : Weight) (P : Int → Prop) : Prop :=
  match w with
  | .infinity => ∀ z, ¬ P z
  | .finite z => P z ∧ ∀ x, P x → x≤z

theorem represents_negated (w : Weight) (P : Int → Prop)
    (repr : Represents w (fun z => P (-z))) : RepresentsMaximum (negate w) P := by
  cases w with
  | infinity =>
    intro z hz
    exact repr (-z) (by simpa only [Int.neg_neg] using hz)
  | finite v =>
    exact ⟨repr.1,fun z hz => by
      have h := repr.2 (-z) (by simpa only [Int.neg_neg] using hz)
      omega⟩

theorem max_power_represents {n : Nat} (A : Matrix n) (t : Nat) (i j : Fin n) :
    RepresentsMaximum (maxPower A t i j) (MatrixWalk A i t j) := by
  rw [max_power_duality]
  have h := power_represents (negateMatrix A) t i j
  have dual := represents_congr _ _ _ (fun z => matrix_walk_negate_iff A i j t z) h
  exact represents_negated _ _ dual

theorem binary_minimum_walk_correct {n : Nat} (A : Dense n) (t : Nat) (i j : Fin n) :
    Represents (entries (binaryPower A t).matrix i j) (MatrixWalk (entries A) i t j) := by
  rw [binary_power_correct]
  exact power_represents ..

theorem binary_maximum_walk_correct {n : Nat} (A : Dense n) (t : Nat) (i j : Fin n) :
    RepresentsMaximum (entries (binaryMaximum A t).matrix i j) (MatrixWalk (entries A) i t j) := by
  rw [binary_maximum_correct]
  exact max_power_represents ..

end Tropical
end Ohlc
