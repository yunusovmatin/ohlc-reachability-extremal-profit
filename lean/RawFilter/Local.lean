import RawFilter.Entry
set_option autoImplicit false
namespace Ohlc.RawFilter
open Weighted Storage Arena Bit VertexArena CacheArena StoredPreparation ChargedGraph

def rawFilterBitCost (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) : Nat :=
  (filteredCached I b fit w width).result.bitOperations

theorem raw_filter_bit_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) :
    rawFilterBitCost I b fit w width≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 :=
  (filteredCached I b fit w width).charge

theorem finished_filter_history (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (raw : RawRun I b fit) :
    let result := (finishFilteredAt I b w width fit raw).result
    result.heap.allocatedWords=
      raw.result.heap.allocatedWords+7*raw.result.value.count+7*result.value.filteredCount := by
  dsimp only
  have finish (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
      (eq : run=fullFilter I b fit raw)
      (history : run.state.heap.allocatedWords=raw.result.heap.allocatedWords+7*raw.result.value.count) :
      let result := (finishOn I b w width fit raw run eq).result
      result.heap.allocatedWords=
        raw.result.heap.allocatedWords+7*raw.result.value.count+7*result.value.filteredCount := by
    unfold finishOn assembleFilteredAt
    have account (r : ReverseStage run.state.heap (global_large I b) run.state.output run.state.accepted
        (zeroAt w width)) :
        r.result.heap.allocatedWords=
          raw.result.heap.allocatedWords+7*raw.result.value.count+7*run.state.accepted :=
      r.words_eq.trans (congrArg (· + 7*run.state.accepted) history)
    exact account _
  exact finish _ (full_filter_at_exact I b w width fit raw) (stored_full_filter I b fit w width raw).2.2.1

theorem installed_preparation_tape (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) (w : Nat) (width : w=globalWidth I b) :
    let p := prepareObserved I b fit c w width
    let s := fromPrepared I b fit c p
    let run := runCached I b fit w width p.packet.count.val p.dimension c pad neg s.remaining s 0
    CodesRep p.state.heap (global_large I b) p.state.ptr (CandidateArena.reference I c) ∧
    p.state.remaining=(CandidateArena.reference I c).length ∧
    p.state.remaining≤1401*(N I+1)^3 ∧
    run.1.remaining=0 ∧ Extension s.heap run.1.heap := by
  dsimp only
  have eq := (prepare_observed_exact I b fit c w width).trans
    (ChargedProducer.prepare_observed_exact I b fit c w width).symm
  rw [eq]
  have tape := ChargedProducer.observed_tape I b fit c w width
  have loop := ChargedProducer.installed_loop_tape I b fit c pad neg w width
  exact ⟨tape.1,tape.2.1,tape.2.2.1,loop.1,loop.2.1⟩

end Ohlc.RawFilter
