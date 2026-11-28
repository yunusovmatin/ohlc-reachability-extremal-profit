import Ohlc.ScatterMatrix

set_option autoImplicit false
namespace Ohlc
namespace Scatter
open Weighted Tropical

/-- All matrices are prepared by one scatter pass; ranks and vertices are cached inputs. -/
def matrix (I : Instance) (c : Component) (pad neg : Bool) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) (t : Nat) : Dense vs.length :=
  let adjacency := prepare I c pad neg vs agree
  let labels := ranks I vs
  let Z := Efficient.closure adjacency.zero (fun i => labels[i])
  exactResourceMinimum Z adjacency.one t

def scalar (I : Instance) (c : Component) (pad neg : Bool) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) (t : Nat) : Weight :=
  let D := matrix I c pad neg vs agree t
  let a := lookup I vs agree sourceVertex (source_valid I)
  let b := lookup I vs agree (.terminal c.terminal) trivial
  entries D a b

theorem zero_prepared (I : Instance) (c : Component) (pad neg : Bool) :
    (prepare I c pad neg (Bridge.vertices I) rfl).zero=tabulate (Bridge.adjacency I c pad neg 0) := by
  have h := prepare_canonical I c pad neg 0
  change entries (prepare I c pad neg (Bridge.vertices I) rfl).zero=_ at h
  rw [← tabulate_entries (prepare I c pad neg (Bridge.vertices I) rfl).zero,h]

theorem one_prepared (I : Instance) (c : Component) (pad neg : Bool) :
    (prepare I c pad neg (Bridge.vertices I) rfl).one=tabulate (Bridge.adjacency I c pad neg 1) := by
  have h := prepare_canonical I c pad neg 1
  change entries (prepare I c pad neg (Bridge.vertices I) rfl).one=_ at h
  rw [← tabulate_entries (prepare I c pad neg (Bridge.vertices I) rfl).one,h]

theorem matrix_canonical (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
    entries (matrix I c pad neg (Bridge.vertices I) rfl t)=Bridge.optimum I c pad neg t := by
  have labels : (fun i : Bridge.Index I => (ranks I (Bridge.vertices I))[i])=
      (fun i => rank I (Bridge.decode I i)) := by
    funext i; exact rank_value I _ i
  have zz : Efficient.closure (tabulate (Bridge.adjacency I c pad neg 0))
      (fun i => rank I (Bridge.decode I i))=tabulate (Bridge.zero I c pad neg) :=
    Efficient.zero_array_agrees I c pad neg
  unfold matrix
  dsimp only
  rw [zero_prepared,one_prepared,labels,zz]
  by_cases hz : t=0
  · subst t; simp [exactResourceMinimum,Bridge.optimum,entries_tabulate]
  · simp only [exactResourceMinimum,if_neg hz,binary_power_correct,entries_product,
      entries_tabulate,Bridge.optimum,Bridge.block,Bridge.unit]

theorem scalar_agrees (I : Instance) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (t : Nat) :
    scalar I c pad neg vs agree t=
      Bridge.optimum I c pad neg t (Bridge.sourceIndex I) (Bridge.terminalIndex I c) := by
  subst vs
  unfold scalar
  dsimp only
  rw [matrix_canonical]
  rfl

def componentMinimum (I : Instance) (c : Component) : Weight :=
  let vs := vertices I
  scalar I c true false vs (vertices_agree I) (budget I.params c)

def componentMaximum (I : Instance) (c : Component) : Weight :=
  let vs := vertices I
  negate (scalar I c true true vs (vertices_agree I) (budget I.params c))

theorem component_minimum_agrees (I : Instance) (c : Component) :
    componentMinimum I c=Output.componentMinimum I c := by
  rw [Output.componentMinimum,Efficient.minimum_agrees,Bridge.minimum_spec]
  exact scalar_agrees I c true false _ _ _

theorem component_maximum_agrees (I : Instance) (c : Component) :
    componentMaximum I c=Output.componentMaximum I c := by
  rw [Output.componentMaximum,Efficient.maximum_agrees,Bridge.maximum_spec]
  exact congrArg negate (scalar_agrees I c true true _ _ _)

def markedMinimum (I : Instance) : Weight :=
  choose (componentMinimum I .markedLive) (choose (componentMinimum I .markedNonloss) (componentMinimum I .markedLoss))
def markedMaximum (I : Instance) : Weight :=
  maxChoose (componentMaximum I .markedLive) (maxChoose (componentMaximum I .markedNonloss) (componentMaximum I .markedLoss))
def quotaMinimum (I : Instance) : Weight := choose (componentMinimum I .quotaNonloss) (componentMinimum I .quotaLoss)
def quotaMaximum (I : Instance) : Weight := maxChoose (componentMaximum I .quotaNonloss) (componentMaximum I .quotaLoss)
def quotaUnreachable (I : Instance) : Bool := decide (quotaMinimum I=.infinity)

structure Results where
  markedLo : Weight
  markedHi : Weight
  quotaLo : Weight
  quotaHi : Weight
  quotaEmpty : Bool

def evaluate (I : Instance) : Results :=
  let ml := markedMinimum I
  let mh := markedMaximum I
  let ql := quotaMinimum I
  let qh := quotaMaximum I
  ⟨ml,mh,ql,qh,decide (ql=.infinity)⟩

theorem outputs_agree (I : Instance) :
    markedMinimum I=Output.markedMinimum I ∧ markedMaximum I=Output.markedMaximum I ∧
    quotaMinimum I=Output.quotaMinimum I ∧ quotaMaximum I=Output.quotaMaximum I ∧
    quotaUnreachable I=Output.quotaUnreachable I := by
  simp only [markedMinimum,markedMaximum,quotaMinimum,quotaMaximum,quotaUnreachable,
    component_minimum_agrees,component_maximum_agrees,Output.markedMinimum,Output.markedMaximum,
    Output.quotaMinimum,Output.quotaMaximum,Output.quotaUnreachable,and_self]

/-- The full output evaluator uses scatter preparation; the old adjacency is a specification only. -/
theorem all_outputs_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (markedMinimum I) (ControllerMarked I) ∧
    RepresentsMaximum (markedMaximum I) (ControllerMarked I) ∧
    Represents (quotaMinimum I) (ControllerQuota I) ∧
    RepresentsMaximum (quotaMaximum I) (ControllerQuota I) ∧
    (quotaUnreachable I=true ↔ ¬ ∃ w, ControllerQuota I w) := by
  obtain ⟨lo,hi,qlo,qhi,empty⟩ := outputs_agree I
  rw [lo,hi,qlo,qhi,empty]
  have h := Output.all_outputs_correct I gap
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

theorem evaluate_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (evaluate I).markedLo (ControllerMarked I) ∧
    RepresentsMaximum (evaluate I).markedHi (ControllerMarked I) ∧
    Represents (evaluate I).quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (evaluate I).quotaHi (ControllerQuota I) ∧
    ((evaluate I).quotaEmpty=true ↔ ¬ ∃ w, ControllerQuota I w) := all_outputs_correct I gap

theorem regression_matrix (t : Nat) :
    scalar Bridge.Regression.I .quotaLoss false false (vertices Bridge.Regression.I)
        (vertices_agree _) t=
      entries (Bridge.minimum Bridge.Regression.I .quotaLoss false t)
        Bridge.Regression.start Bridge.Regression.finish := by
  rw [Bridge.minimum_spec]
  exact scalar_agrees _ _ _ _ _ _ _

theorem regression_extrema :
    scalar Bridge.Regression.I .quotaLoss false false (vertices Bridge.Regression.I) (vertices_agree _) 1=.finite (-3) ∧
    negate (scalar Bridge.Regression.I .quotaLoss false true (vertices Bridge.Regression.I) (vertices_agree _) 1)=.finite (-1) ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  constructor
  · rw [regression_matrix]; exact Bridge.Regression.regression_minimum
  · constructor
    · have h := scalar_agrees Bridge.Regression.I .quotaLoss false true (vertices _) (vertices_agree _) 1
      have maximum := Bridge.Regression.regression_maximum
      rw [Bridge.maximum_spec] at maximum
      rw [h]
      exact maximum
    · exact Bridge.Regression.support4

end Scatter
end Ohlc
