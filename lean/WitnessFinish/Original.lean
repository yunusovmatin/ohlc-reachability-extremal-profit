import WitnessFinish.Root
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Weighted Tropical Bit Witness
open TenStore (get signAt componentAt)

def summary {n : Nat} (r : Option (Winner n)) : Option (Fin 10×Int×Int) :=
  r.map (fun w => (w.index,w.signedGain,w.profit))

def selectedSummary (f : Fin 10 → Weight) (ids : List (Fin 10)) : Option (Fin 10×Int×Int) :=
  (Witness.select f ids).map (fun (i,w) => (i,w,Bridge.sign (signAt i) w))

theorem integrated_summary (I : Instance) (b : Nat) (fit : InputFits I b) (ids : List (Fin 10)) :
    summary (WitnessIntegration.selectGroup (WitnessIntegration.tenQueries I b fit) ids)=
      selectedSummary (WitnessIntegration.cachedScalar (WitnessIntegration.tenQueries I b fit)) ids := by
  let ts := WitnessIntegration.tenQueries I b fit
  change summary (WitnessIntegration.selectGroup ts ids)=selectedSummary (WitnessIntegration.cachedScalar ts) ids
  cases h : Witness.select (WitnessIntegration.cachedScalar ts) ids with
  | none => rw [WitnessIntegration.selectGroup,selectedSummary,h]; rfl
  | some x =>
    rcases x with ⟨i,w⟩
    have v := (select_member (WitnessIntegration.cachedScalar ts) ids i w h).2
    cases t : (get ts i).terminal with
    | none => simp [WitnessIntegration.cachedScalar,t,rootWeight] at v
    | some r =>
      rw [WitnessIntegration.selectGroup,selectedSummary,h]
      dsimp only
      rw [t]
      rfl

theorem original_summary (I : Instance) (ids : List (Fin 10)) :
    summary (Witness.selectGroup I (Witness.tenQueries I) ids)=
      selectedSummary (Witness.cachedScalar I (Witness.tenQueries I)) ids := by
  let ts := Witness.tenQueries I
  change summary (Witness.selectGroup I ts ids)=selectedSummary (Witness.cachedScalar I ts) ids
  cases h : Witness.select (Witness.cachedScalar I ts) ids with
  | none => rw [Witness.selectGroup,selectedSummary,h]; rfl
  | some x =>
    rcases x with ⟨i,w⟩
    have v := (select_member (Witness.cachedScalar I ts) ids i w h).2
    cases t : (get ts i).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I (componentAt i)] with
    | none =>
      change rootWeight ((get ts i).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I (componentAt i)])=.finite w at v
      rw [t] at v
      cases v
    | some r =>
      rw [Witness.selectGroup,selectedSummary,h]
      dsimp only
      rw [t]
      rfl

theorem original_choice_precedence (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) :
    summary (interpretedChoice (n:=(Bridge.vertices I).length) (g.pick (construct I b fit).winners))=
      summary (Witness.selectGroup I (Witness.tenQueries I) g.ids) := by
  rw [construct_choice,integrated_summary,original_summary]
  have same : WitnessIntegration.cachedScalar (WitnessIntegration.tenQueries I b fit)=Witness.cachedScalar I (Witness.tenQueries I) := by
    funext i
    rw [WitnessIntegration.cached_scalar_value,Witness.cached_scalar_value]
  rw [same]

theorem original_numerics (I : Instance) (b : Nat) (fit : InputFits I b) :
    (construct I b fit).value=(Witness.buildWitnesses I).values :=
  (construct_value I b fit).trans (Witness.constructed_values I b fit).symm

end Ohlc.WitnessFinish
