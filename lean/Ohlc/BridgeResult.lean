import Ohlc.BridgePower

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

def Support (I : Instance) (c : Component) (pad : Bool) (i j : Index I) (t : Nat) (w : Int) : Prop :=
  ∃ es, Walk I (Legal I c pad) (decode I i) es (decode I j) t w

def maxAdjacency (I : Instance) (c : Component) (pad : Bool) (t : Nat) : Matrix (vertices I).length :=
  negateMatrix (adjacency I c pad true t)
def maxZero (I : Instance) (c : Component) (pad : Bool) : Matrix (vertices I).length :=
  negateMatrix (zero I c pad true)

def minimum (I : Instance) (c : Component) (pad : Bool) (t : Nat) : Dense (vertices I).length :=
  exactResourceMinimum (tabulate (zero I c pad false)) (tabulate (unit I c pad false)) t
def maximum (I : Instance) (c : Component) (pad : Bool) (t : Nat) : Dense (vertices I).length :=
  exactResourceMaximum (tabulate (maxZero I c pad)) (tabulate (maxAdjacency I c pad 1)) t

theorem minimum_spec (I : Instance) (c : Component) (pad : Bool) (t : Nat) :
    entries (minimum I c pad t)=optimum I c pad false t := by
  by_cases hz : t=0
  · subst t; simp [minimum,exactResourceMinimum,optimum,entries_tabulate]
  · simp only [minimum,exactResourceMinimum,if_neg hz,binary_power_correct,entries_product,
      entries_tabulate,optimum,block,unit]

theorem maximum_spec (I : Instance) (c : Component) (pad : Bool) (t : Nat) :
    entries (maximum I c pad t)=negateMatrix (optimum I c pad true t) := by
  by_cases hz : t=0
  · subst t; simp [maximum,exactResourceMaximum,optimum,entries_tabulate,maxZero]
  · simp only [maximum,exactResourceMaximum,if_neg hz,binary_maximum_correct,
      denseMaxProduct,entries_tabulate,maxZero,maxAdjacency,maxProduct,
      negate_matrix_involution,max_power_duality,optimum,block,unit]

theorem reach_unsigned (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) (z : Int) :
    Reach I c pad false (decode I i) (decode I j) t z ↔ Support I c pad i j t z := by
  constructor
  · rintro ⟨es,w,walk,eq⟩
    change z=w at eq
    subst z; exact ⟨es,walk⟩
  · rintro ⟨es,walk⟩; exact ⟨es,z,walk,rfl⟩

theorem reach_negated (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) (z : Int) :
    Reach I c pad true (decode I i) (decode I j) t z ↔ Support I c pad i j t (-z) := by
  constructor
  · rintro ⟨es,w,walk,eq⟩
    change z= -w at eq
    have he : -z=w := by omega
    exact ⟨es,by rw [he]; exact walk⟩
  · rintro ⟨es,walk⟩
    exact ⟨es,-z,walk,by simp [sign]⟩

theorem minimum_represents (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) :
    Represents (entries (minimum I c pad t) i j) (Support I c pad i j t) := by
  rw [minimum_spec]
  exact represents_congr _ _ _ (reach_unsigned I c pad t i j) (optimum_represents I c pad false t i j)

theorem maximum_represents (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) :
    RepresentsMaximum (entries (maximum I c pad t) i j) (Support I c pad i j t) := by
  rw [maximum_spec]
  exact represents_negated _ _ (represents_congr _ _ _ (reach_negated I c pad t i j)
    (optimum_represents I c pad true t i j))

theorem represents_infinity (a : Weight) (P : Int → Prop) (repr : Represents a P) :
    a=.infinity ↔ ¬ ∃ w, P w := by
  cases a with
  | infinity => exact ⟨fun _ ⟨w,hw⟩ => repr w hw,fun _ => rfl⟩
  | finite v =>
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (h ⟨v,repr.1⟩)

theorem maximum_infinity (a : Weight) (P : Int → Prop) (repr : RepresentsMaximum a P) :
    a=.infinity ↔ ¬ ∃ w, P w := by
  cases a with
  | infinity => exact ⟨fun _ ⟨w,hw⟩ => repr w hw,fun _ => rfl⟩
  | finite v =>
    constructor
    · intro h; contradiction
    · intro h; exact False.elim (h ⟨v,repr.1⟩)

/-- Actual binary matrix outputs optimise original tagged OHLC graph walks at exact resource T. -/
theorem corrected_bridge (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) :
    Represents (entries (minimum I c pad t) i j) (Support I c pad i j t) ∧
    RepresentsMaximum (entries (maximum I c pad t) i j) (Support I c pad i j t) ∧
    (entries (minimum I c pad t) i j=.infinity ↔ ¬ ∃ w, Support I c pad i j t w) ∧
    (entries (maximum I c pad t) i j=.infinity ↔ ¬ ∃ w, Support I c pad i j t w) :=
  ⟨minimum_represents I c pad t i j,maximum_represents I c pad t i j,
    represents_infinity _ _ (minimum_represents I c pad t i j),
    maximum_infinity _ _ (maximum_represents I c pad t i j)⟩

theorem finite_minimum (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) (v : Int)
    (finite : entries (minimum I c pad t) i j=.finite v) :
    Support I c pad i j t v ∧ ∀ w, Support I c pad i j t w → v≤w := by
  have h := minimum_represents I c pad t i j
  rw [finite] at h
  exact h

theorem finite_maximum (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Index I) (v : Int)
    (finite : entries (maximum I c pad t) i j=.finite v) :
    Support I c pad i j t v ∧ ∀ w, Support I c pad i j t w → w≤v := by
  have h := maximum_represents I c pad t i j
  rw [finite] at h
  exact h

theorem padded_support_erasure (I : Instance) (c : Component) (i j : Index I) (t : Nat) (w : Int)
    (support : Support I c true i j t w) :
    ∃ es physical, PhysicalWalk I (decode I i) (stripPadding es) (decode I j) physical w ∧
      t=physical+paddingCount es := by
  obtain ⟨es,walk⟩ := support
  obtain ⟨physical,hw,hc⟩ := padded_erasure I c walk
  exact ⟨es,physical,hw,hc⟩

end Bridge
end Ohlc
