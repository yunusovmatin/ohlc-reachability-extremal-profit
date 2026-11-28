import CompleteVerifier.Frame
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier
open StoredPreparation MatrixStore RankedStore PowerStore
attribute [local irreducible] Bridge.vertices StoredPreparation.prepare

structure Meta (q : Nat) where
  count : Word q
  start : Word q
  finish : Word q
  units : Word q

def metadata (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    BitWork (Meta (globalWidth I b)) :=
  let q := globalWidth I b
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := StoredPreparation.prepare I b fit c true neg
  let f := loadPrepared prep.heap prep.value (record_space I b)
  let count := readBudget prep.heap (global_large I b) f.value
  ⟨⟨f.value.count,f.value.start,f.value.finish,count.value⟩,
    prep.bitOperations+f.bitOperations+count.bitOperations+32*fee q⟩

theorem metadata_values (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    let out := (metadata I b fit id).value
    let c := TenStore.componentAt id
    out.count.val=(Bridge.vertices I).length ∧ out.start.val=(Bridge.sourceIndex I).val ∧
      out.finish.val=(Bridge.terminalIndex I c).val ∧ out.units.val=budget I.params c := by
  dsimp only [metadata]
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := StoredPreparation.prepare I b fit c true neg
  have ready : Prepared I b prep.heap prep.value c neg := prepare_rep I b fit c true neg
  have facts := loaded_facts I b prep.heap prep.value c neg ready
  refine ⟨loaded_count I b prep.heap prep.value c neg ready,?_,?_,
    loaded_budget_value I b prep.heap prep.value c neg ready⟩
  · rw [facts.start_eq]
    simp only [preparedView,GraphBit.queryValue,Arithmetic.lookup_work_value,Bridge.sourceIndex,Bridge.encode]
  · rw [facts.finish_eq]
    simp only [preparedView,GraphBit.queryValue,Arithmetic.lookup_work_value,Bridge.terminalIndex,Bridge.encode]
    rfl

theorem metadata_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    (metadata I b fit id).bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2+105*fee (globalWidth I b) := by
  have prep := prepare_cost I b fit (TenStore.componentAt id) true (TenStore.signAt id)
  simp only [metadata,load_prepared_cost,budget_read_cost]
  omega

/-- Header identity, sign, padding, and slot count are checked by the packed
    parser. The two instance-specific comparisons use stored metadata. -/
def shapeGate {w q : Nat} (h : QueryHeader w) (m : Meta q) : Bool :=
  decide (h.dimension.val=m.count.val ∧ h.budget.val=m.units.val)

theorem shape_gate_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1))
    (facts : HeaderOK (widened_large (global_large I b)) id a.hdr ∧
      a.cells.length=StoredNodes.headerCount a.hdr) :
    shapeGate a.hdr (metadata I b fit id).value=true ↔
      QueryShape I (widened_large (global_large I b)) id a := by
  have v := metadata_values I b fit id
  dsimp only at v
  unfold shapeGate QueryShape
  simp only [decide_eq_true_eq,v.1,v.2.2.2,facts.1,true_and]
  exact ⟨fun h => ⟨h.1,h.2,facts.2⟩,fun h => ⟨h.1,h.2.1⟩⟩

end Ohlc.CompleteVerifier

