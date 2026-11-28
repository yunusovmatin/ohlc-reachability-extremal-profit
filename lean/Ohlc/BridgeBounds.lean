import Ohlc.BridgeMax

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Weighted Tropical

def sourceIndex (I : Instance) : Index I := encode I sourceVertex (source_valid I)
def terminalIndex (I : Instance) (c : Component) : Index I := encode I (.terminal c.terminal) trivial
theorem decode_source_index (I : Instance) : decode I (sourceIndex I)=sourceVertex := decode_encode I _ _
theorem decode_terminal_index (I : Instance) (c : Component) :
    decode I (terminalIndex I c)=.terminal c.terminal := decode_encode I _ _

theorem minimum_bound (a : Weight) (P : Int → Prop) (repr : Represents a P)
    (w : Int) (hw : P w) : ∃ v, a=.finite v ∧ P v ∧ v≤w := by
  cases a with
  | infinity => exact False.elim (repr w hw)
  | finite v => exact ⟨v,rfl,repr.1,repr.2 w hw⟩

theorem maximum_bound (a : Weight) (P : Int → Prop) (repr : RepresentsMaximum a P)
    (w : Int) (hw : P w) : ∃ v, a=.finite v ∧ P v ∧ w≤v := by
  cases a with
  | infinity => exact False.elim (repr w hw)
  | finite v => exact ⟨v,rfl,repr.1,repr.2 w hw⟩

theorem every_walk_minimum_bound (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (w : Int) (walk : Support I c pad i j t w) :
    ∃ v, entries (minimum I c pad t) i j=.finite v ∧ Support I c pad i j t v ∧ v≤w :=
  minimum_bound _ _ (minimum_represents I c pad t i j) w walk

theorem every_walk_maximum_bound (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (w : Int) (walk : Support I c pad i j t w) :
    ∃ v, entries (maximum I c pad t) i j=.finite v ∧ Support I c pad i j t v ∧ w≤v :=
  maximum_bound _ _ (maximum_represents I c pad t i j) w walk

theorem every_edge_minimum_bound (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (w : Int) (edge : EdgeRel I c pad false t i j w) :
    ∃ v, adjacency I c pad false t i j=.finite v ∧ EdgeRel I c pad false t i j v ∧ v≤w :=
  minimum_bound _ _ (adjacency_represents I c pad false t i j) w edge

theorem every_edge_maximum_bound (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (w : Int) (edge : EdgeRel I c pad false t i j w) :
    ∃ v, maxAdjacency I c pad t i j=.finite v ∧ EdgeRel I c pad false t i j v ∧ w≤v :=
  maximum_bound _ _ (maximum_adjacency_represents I c pad t i j) w edge

theorem finite_adjacency_attained (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (v : Int) (finite : adjacency I c pad false t i j=.finite v) :
    EdgeRel I c pad false t i j v := by
  have h := adjacency_represents I c pad false t i j
  rw [finite] at h
  exact h.1

theorem finite_maximum_adjacency_attained (I : Instance) (c : Component) (pad : Bool) (t : Nat)
    (i j : Index I) (v : Int) (finite : maxAdjacency I c pad t i j=.finite v) :
    EdgeRel I c pad false t i j v := by
  have h := maximum_adjacency_represents I c pad t i j
  rw [finite] at h
  exact h.1

theorem physical_adjacency_attained (I : Instance) (c : Component) (t : Nat)
    (i j : Index I) (v : Int) (finite : adjacency I c false false t i j=.finite v) :
    ∃ e, PhysicalEdge I e ∧ source I e=decode I i ∧ target I e=decode I j ∧
      resource e=t ∧ v=weight I e :=
  finite_adjacency_attained I c false t i j v finite

theorem physical_maximum_adjacency_attained (I : Instance) (c : Component) (t : Nat)
    (i j : Index I) (v : Int) (finite : maxAdjacency I c false t i j=.finite v) :
    ∃ e, PhysicalEdge I e ∧ source I e=decode I i ∧ target I e=decode I j ∧
      resource e=t ∧ v=weight I e :=
  finite_maximum_adjacency_attained I c false t i j v finite

theorem minimum_zero (I : Instance) (c : Component) (pad : Bool) :
    entries (minimum I c pad 0)=zero I c pad false := by rw [minimum_spec]; rfl

theorem maximum_zero (I : Instance) (c : Component) (pad : Bool) :
    entries (maximum I c pad 0)=maxZero I c pad := by rw [maximum_spec]; rfl

end Bridge
end Ohlc
