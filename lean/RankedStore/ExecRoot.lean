import RankedStore.ExecClosure
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

def closurePreparedExec (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+closureNodes (loadPrepared H ref (record_space I b)).value.count.val<2^(globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let read:=loadPrepared H ref (record_space I b)
  let core:=closureExec H (global_large I b) (loadedDimension I b H ref c neg ready) read.value.zero read.value.labels room
    ⟨3*2^b,loadedZeroValid I b fit H ref c neg ready,by
      rw [loaded_count I b H ref c neg ready];exact closure_data_margin I b c neg⟩
  ⟨core.value,core.heap,read.bitOperations+core.bitOperations+32*fee (globalWidth I b)⟩

theorem closure_prepared_exec_eq (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+closureNodes (loadPrepared H ref (record_space I b)).value.count.val<2^(globalWidth I b)) :
    closurePreparedExec I b fit H ref c neg ready room=closurePrepared I b fit H ref c neg ready room := by
  unfold closurePreparedExec closurePrepared
  dsimp only
  rw [closure_exec_eq H (global_large I b) (loadedDimension I b H ref c neg ready)
    (loadPrepared H ref (record_space I b)).value.zero (loadPrepared H ref (record_space I b)).value.labels
    (3*2^b) (loadedZeroValid I b fit H ref c neg ready) room
    (by rw [loaded_count I b H ref c neg ready];exact closure_data_margin I b c neg)]

def actualClosureExec (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let prep:=StoredPreparation.prepare I b fit c true neg
  let ready : Prepared I b prep.heap prep.value c neg:=prepare_rep I b fit c true neg
  closurePreparedExec I b fit prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready]
    exact actual_closure_room I b fit c neg)

theorem actual_closure_exec_eq (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    actualClosureExec I b fit c neg=actualClosure I b fit c neg := by
  unfold actualClosureExec actualClosure
  exact closure_prepared_exec_eq I b fit _ _ c neg _ _

/-- The selected executable root: bound witnesses occur only in Prop, while all
    runtime matrix/rank/index data come from stored A1 fields. Stage cost excludes A1. -/
theorem complete_stored_ranked_closure_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep:=StoredPreparation.prepare I b fit c true neg
    let n:=(Bridge.vertices I).length
    let out:=actualClosureExec I b fit c neg
    QueryClosure I b c out.heap out.value (queryPreparation I (buildCache I).value c true neg).value ∧
    Extension prep.heap out.heap ∧ out.value.val<out.heap.next ∧
    out.heap.next≤10000*(N I+1)^4 ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤300000*(N I+1)^6 ∧
    out.heap.allocatedWords*globalWidth I b≤24000000*(N I+1)^6*combinedWidth I b ∧
    out.bitOperations≤2048*(n+1)^3*fee (globalWidth I b) ∧
    out.bitOperations≤2000000000000000*(N I+1)^6*(combinedWidth I b)^2 ∧
    (∀addr : Address (globalWidth I b),decodeAddress (globalWidth I b) (encodeAddress addr).1 (encodeAddress addr).2=some addr ∧
      natWidth (encodeAddress addr).1+natWidth (encodeAddress addr).2≤160*combinedWidth I b) := by
  dsimp only
  rw [actual_closure_exec_eq]
  exact actual_stored_closure_root I b fit c neg
end Ohlc.RankedStore
