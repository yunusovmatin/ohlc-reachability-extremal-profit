import Ohlc.PreparationOutputs

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted Tropical

theorem actual_filter_charge (I : Instance) (C : Cache I) :
    (filtered I C (vertexCandidates I C)).charge≤
      (32*((N I+1)*(N I+1)))*(104*(N I+1))+1 := by
  have f := filtered_charge I C (vertexCandidates I C)
  have m : (vertexCandidates I C).length≤32*((N I+1)*(N I+1)) := by
    rw [vertex_candidates_agree]; exact vertex_quadratic_bound I
  have s := instance_critical_bound I
  change I.critical.length≤24*N I+3 at s
  rw [C.critical_eq,C.bars_eq] at f
  change (filtered I C (vertexCandidates I C)).charge≤
    (vertexCandidates I C).length*(3*I.critical.length+6*N I+17)+1 at f
  have small : 3*I.critical.length+6*N I+17≤104*(N I+1) := by omega
  have prod := Nat.mul_le_mul m small
  omega

def vertexTailCharge (I : Instance) (C : Cache I) : Nat :=
  let filtered := filtered I C (vertexCandidates I C)
  filtered.charge+Scatter.uniqueCharge filtered.value+10

theorem vertex_tail_charge (I : Instance) (C : Cache I) :
    vertexTailCharge I C≤(32*((N I+1)*(N I+1)))*(104*(N I+1))+1+
      8*((32*((N I+1)*(N I+1))+1)*(32*((N I+1)*(N I+1))+1))+10 := by
  have f := actual_filter_charge I C
  have unique := Scatter.unique_charge_bound (filtered I C (vertexCandidates I C)).value
  have len : (filtered I C (vertexCandidates I C)).value.length≤32*((N I+1)*(N I+1)) := by
    rw [filtered_value,vertex_candidates_agree]
    exact Nat.le_trans (List.length_filter_le _ _) (vertex_quadratic_bound I)
  have sq := Nat.mul_le_mul (Nat.add_le_add_right len 1) (Nat.add_le_add_right len 1)
  have eight := Nat.mul_le_mul_left 8 sq
  dsimp only [vertexTailCharge]
  omega

def edgeStepCharge (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) (e : Code) : Nat :=
  let checked := evaluateEdge I C c pad e
  checked.charge+24+if checked.value.allowed then
    Scatter.lookupCharge checked.value.origin vs+Scatter.lookupCharge checked.value.destination vs+4*vs.length else 0

theorem step_charge_agrees (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) (e : Code) :
    edgeStepCharge I C c pad vs e=Scatter.stepCharge I c pad vs (fun f => (evaluateEdge I C c pad f).charge) e := by
  have allowed := edge_allowed I C c pad e
  have fields := edge_fields I C c pad e
  have equal := bool_decide _ _ allowed
  simp only [edgeStepCharge,Scatter.stepCharge,equal,fields.1,fields.2.1,decide_eq_true_eq]

def edgeLoopCharge (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) : List Code → Nat
  | [] => 0
  | e::es => edgeStepCharge I C c pad vs e+edgeLoopCharge I C c pad vs es

theorem loop_charge_agrees (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) (es : List Code) :
    edgeLoopCharge I C c pad vs es=Scatter.loopCharge I c pad vs (fun f => (evaluateEdge I C c pad f).charge) es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [edgeLoopCharge,Scatter.loopCharge,step_charge_agrees,ih]

theorem edge_sum_charge (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (es : List Code) :
    natSum es (fun e => (evaluateEdge I C c pad e).charge)≤es.length*(309*N I+132) :=
  nat_sum_bound es _ _ (fun e _ => edge_charge_linear I C c pad e)

/-- Unlike the earlier parametric bound, this has no deferred Code-to-Nat argument. -/
theorem scatter_charge_closed (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) (es : List Code) :
    2*(vs.length*vs.length)+edgeLoopCharge I C c pad vs es ≤
      2*(vs.length*vs.length)+es.length*(309*N I+20*vs.length+158) := by
  rw [loop_charge_agrees]
  have loop := Scatter.loop_charge_bound I c pad vs (fun f => (evaluateEdge I C c pad f).charge) es
  have summed := edge_sum_charge I C c pad es
  simp only [Nat.mul_add] at summed loop ⊢
  have eq : es.length*(309*N I)+es.length*(20*vs.length)+es.length*158=
      es.length*(309*N I)+es.length*132+(es.length*(20*vs.length)+es.length*26) := by omega
  rw [eq]
  omega

theorem actual_scatter_charge (I : Instance) (C : Cache I) (c : Component) (pad : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    2*(vs.length*vs.length)+edgeLoopCharge I C c pad vs (candidates I C c) ≤
      2*((32*((N I+1)*(N I+1)))*(32*((N I+1)*(N I+1))))+
      (1400*((N I+1)*((N I+1)*(N I+1)))+1)*
        (309*N I+20*(32*((N I+1)*(N I+1)))+158) := by
  have d : vs.length≤32*((N I+1)*(N I+1)) := by rw [agree]; exact Efficient.dimension_bound I
  have e : (candidates I C c).length≤1400*((N I+1)*((N I+1)*(N I+1)))+1 := by
    rw [candidates_agree]; exact padded_cubic_bound I c
  have base := scatter_charge_closed I C c pad vs (candidates I C c)
  have square := Nat.mul_le_mul d d
  have twice := Nat.mul_le_mul_left 2 square
  have width : 309*N I+20*vs.length+158≤309*N I+20*(32*((N I+1)*(N I+1)))+158 := by
    have h := Nat.mul_le_mul_left 20 d; omega
  have work := Nat.mul_le_mul e width
  omega

theorem preserved_regression :
    (evaluate Bridge.Regression.I).quotaLo=Output.quotaMinimum Bridge.Regression.I ∧
    (evaluate Bridge.Regression.I).quotaHi=Output.quotaMaximum Bridge.Regression.I ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  rw [evaluate_agrees]
  have values := Scatter.outputs_agree Bridge.Regression.I
  exact ⟨values.2.2.1,values.2.2.2.1,Bridge.Regression.support4⟩

theorem cached_scalar_regression :
    scalar Bridge.Regression.I (buildCache Bridge.Regression.I).value .quotaLoss false false
      (vertices _ (buildCache _).value) (vertices_agree _ _) 1=.finite (-3) ∧
    negate (scalar Bridge.Regression.I (buildCache Bridge.Regression.I).value .quotaLoss false true
      (vertices _ (buildCache _).value) (vertices_agree _ _) 1)=.finite (-1) ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  simp only [scalar_agrees,Scatter.scalar_agrees]
  have h := Scatter.regression_extrema
  simp only [Scatter.scalar_agrees] at h
  exact h

end Preparation
end Ohlc
