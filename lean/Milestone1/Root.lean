import Milestone1.Encoding

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

/-- Strongest new checked root. This is explicitly the already-prepared MATRIX
    counter, not a whole evaluator bit-complexity or storage-simulation theorem.
    Every width premise needed by that counter is discharged for actual data. -/
theorem checked_matrix_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (neg : Bool) :
    let C:=(buildCache I).value
    let p:=(queryPreparation I C c true neg).value
    let t:=budget I.params c
    (core (width I b) p.matrices.zero p.matrices.one p.labels p.start p.finish t).value=
      preparedScalar I c p t ∧
    (core (width I b) p.matrices.zero p.matrices.one p.labels p.start p.finish t).bitOperations≤
      50000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 ∧
    slots (graphSize I)<2^(width I b) ∧
    ∃A U : WireMatrix (width I b) p.vertices.length,
      decode A=p.matrices.zero ∧ decode U=p.matrices.one := by
  dsimp only
  let C:=(buildCache I).value
  have small:=budget_le_quota I.params c
  exact ⟨(actual_core_counter I b fit C c neg _ small).1,
    actual_core_polynomial I b fit C c neg _ small,
    one_matrix_capacity I b,actual_adjacency_encoding I b fit C c neg⟩

/-- Reuse, rather than redevelop, original physical output correctness. -/
theorem preserved_outputs (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (Preparation.evaluate I).markedLo (ControllerMarked I) ∧
    RepresentsMaximum (Preparation.evaluate I).markedHi (ControllerMarked I) ∧
    Represents (Preparation.evaluate I).quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (Preparation.evaluate I).quotaHi (ControllerQuota I) ∧
    ((Preparation.evaluate I).quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) :=
  Preparation.evaluate_correct I gap

end NumericalBit
end Ohlc
