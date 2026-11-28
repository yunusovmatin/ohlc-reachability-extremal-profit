import WitnessIntegration.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.WitnessIntegration
open Weighted Tropical Witness Bit

def Attains (I : Instance) (out : Output (Bridge.vertices I).length) (winner : Winner (Bridge.vertices I).length) : Prop :=
  let c := TenStore.componentAt winner.index
  let state := (TenStore.get out.queries winner.index).state
  ∃node es completed, ∃execution : DetailedExecution I,
    state.pool.lookup winner.reference=some node ∧
    expand state.pool.lookup (refPriority I winner.reference) winner.reference=some es ∧
    Accepted I c (stripPadding es) completed winner.profit ∧ budget I.params c=completed+paddingCount es ∧
    execution.terminal.control.completed=completed ∧ terminalControl c.terminal completed execution.terminal.control ∧
    schedulePeaks I.params Ohlc.initial execution.ticks=walkPeaks es ∧
    objective I.params c execution.finalPrice execution.terminal=winner.profit

theorem group_attains (I : Instance) (b : Nat) (fit : InputFits I b) (gap : GaplessFrom I.first.O I.bars)
    (ids : List (Fin 10)) (winner : Winner (Bridge.vertices I).length)
    (chosen : selectGroup (tenQueries I b fit) ids=some winner) :
    Attains I (buildWitnesses I b fit) winner := by
  unfold Attains
  simp only [buildWitnesses,ten_queries_at]
  exact selected_winner_physical I b fit ids winner chosen gap

theorem output_attains (I : Instance) (b : Nat) (fit : InputFits I b) (gap : GaplessFrom I.first.O I.bars)
    (winner : Winner (Bridge.vertices I).length) :
    let out := buildWitnesses I b fit
    out.markedLo=some winner ∨ out.markedHi=some winner ∨ out.quotaLo=some winner ∨ out.quotaHi=some winner →
      Attains I out winner := by
  dsimp only
  intro h
  rcases h with h | h | h | h
  · exact group_attains I b fit gap markedLow winner h
  · exact group_attains I b fit gap markedHigh winner h
  · exact group_attains I b fit gap quotaLow winner h
  · exact group_attains I b fit gap quotaHigh winner h
end Ohlc.WitnessIntegration

