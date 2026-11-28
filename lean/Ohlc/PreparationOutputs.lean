import Ohlc.PreparationCritical

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted Tropical

def rankValue (I : Instance) (C : Cache I) : Vertex → Nat
  | .boundary i _ => 2*i
  | .postLoss i _ => 2*i+1
  | .terminal _ => 2*C.size+1
def ranks (I : Instance) (C : Cache I) (vs : List Vertex) : Vector Nat vs.length :=
  Vector.ofFn (fun i => rankValue I C vs[i])
theorem rank_agrees (I : Instance) (C : Cache I) (v : Vertex) : rankValue I C v=rank I v := by
  cases v <;> simp [rankValue,rank,C.size_eq]
theorem ranks_agree (I : Instance) (C : Cache I) (vs : List Vertex) : ranks I C vs=Scatter.ranks I vs := by
  simp only [ranks,Scatter.ranks,rank_agrees]

def matrix (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (t : Nat) : Dense vs.length :=
  let A := prepare I C c pad neg vs agree
  let labels := ranks I C vs
  let Z := Efficient.closure A.zero (fun i => labels[i])
  exactResourceMinimum Z A.one t
theorem matrix_agrees (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (t : Nat) :
    matrix I C c pad neg vs agree t=Scatter.matrix I c pad neg vs agree t := by
  simp only [matrix,Scatter.matrix,prepare_agrees,ranks_agree]

def scalar (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (t : Nat) : Weight :=
  let D := matrix I C c pad neg vs agree t
  let a := Scatter.lookup I vs agree sourceVertex (source_valid I)
  let b := Scatter.lookup I vs agree (.terminal c.terminal) trivial
  entries D a b
theorem scalar_agrees (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (t : Nat) :
    scalar I C c pad neg vs agree t=Scatter.scalar I c pad neg vs agree t := by
  simp only [scalar,Scatter.scalar,matrix_agrees]

def componentMinimum (I : Instance) (C : Cache I) (c : Component) : Weight :=
  let vs := vertices I C
  scalar I C c true false vs (vertices_agree I C) (budget I.params c)
def componentMaximum (I : Instance) (C : Cache I) (c : Component) : Weight :=
  let vs := vertices I C
  negate (scalar I C c true true vs (vertices_agree I C) (budget I.params c))

theorem component_minimum_agrees (I : Instance) (C : Cache I) (c : Component) :
    componentMinimum I C c=Scatter.componentMinimum I c := by
  unfold componentMinimum
  rw [scalar_agrees,Scatter.scalar_agrees,Scatter.component_minimum_agrees,
    Output.componentMinimum,Efficient.minimum_agrees,Bridge.minimum_spec]
theorem component_maximum_agrees (I : Instance) (C : Cache I) (c : Component) :
    componentMaximum I C c=Scatter.componentMaximum I c := by
  unfold componentMaximum
  dsimp only
  rw [scalar_agrees,Scatter.scalar_agrees,Scatter.component_maximum_agrees,
    Output.componentMaximum,Efficient.maximum_agrees,Bridge.maximum_spec]
  rfl

/-- One stored cache is reused across all ten component/sign queries. -/
def evaluate (I : Instance) : Scatter.Results :=
  let C := (buildCache I).value
  let ml := choose (componentMinimum I C .markedLive)
    (choose (componentMinimum I C .markedNonloss) (componentMinimum I C .markedLoss))
  let mh := maxChoose (componentMaximum I C .markedLive)
    (maxChoose (componentMaximum I C .markedNonloss) (componentMaximum I C .markedLoss))
  let ql := choose (componentMinimum I C .quotaNonloss) (componentMinimum I C .quotaLoss)
  let qh := maxChoose (componentMaximum I C .quotaNonloss) (componentMaximum I C .quotaLoss)
  ⟨ml,mh,ql,qh,decide (ql=.infinity)⟩

theorem evaluate_agrees (I : Instance) : evaluate I=Scatter.evaluate I := by
  simp only [evaluate,component_minimum_agrees,component_maximum_agrees,Scatter.evaluate,
    Scatter.markedMinimum,Scatter.markedMaximum,Scatter.quotaMinimum,Scatter.quotaMaximum]

theorem evaluate_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (evaluate I).markedLo (ControllerMarked I) ∧
    RepresentsMaximum (evaluate I).markedHi (ControllerMarked I) ∧
    Represents (evaluate I).quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (evaluate I).quotaHi (ControllerQuota I) ∧
    ((evaluate I).quotaEmpty=true ↔ ¬ ∃ w, ControllerQuota I w) := by
  rw [evaluate_agrees]
  exact Scatter.evaluate_correct I gap

theorem edge_charge_linear (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateEdge I C c pad e).charge≤309*N I+132 := by
  have bound := edge_charge I C c pad e
  have critical := instance_critical_bound I
  change I.critical.length≤24*N I+3 at critical
  rw [C.critical_eq,C.bars_eq] at bound
  change (evaluateEdge I C c pad e).charge≤12*I.critical.length+21*N I+96 at bound
  have h := Nat.mul_le_mul_left 12 critical
  omega

end Preparation
end Ohlc
