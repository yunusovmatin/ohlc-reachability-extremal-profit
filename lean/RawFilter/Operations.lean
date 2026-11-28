import RawFilter.Local
set_option autoImplicit false
namespace Ohlc.RawFilter
open Weighted Storage Arena Bit VertexArena CacheArena

/-- Each step uses the same node-writing action on either branch. Rejection
    retains the old output pointer after advancing the source pointer. -/
theorem step_store_equations (I : Instance) (b : Nat) (w : Nat)
    (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (positive : 0<s.remaining)
    (read : BitWork (Vertex × Word (globalWidth I b)))
    (read_eq : read=getVertex s.heap (global_large I b) s.source)
    (checked : BitWork Bool)
    (checked_eq : checked=checkStored s.heap (global_large I b) raw.result.value.cache s.source)
    (node : StoredVertexStage s.heap (global_large I b) read.value.1 s.output) :
    let step := assembleFilterStepAt I b w width fit raw s positive read read_eq checked checked_eq node
    step.state.source=read.value.2 ∧ step.state.remaining=s.remaining-1 ∧
    step.state.output=(if checked.value=true then node.result.value else s.output) ∧
    step.state.accepted=(if checked.value=true then s.accepted+1 else s.accepted) ∧
    step.state.heap=node.result.heap ∧
    step.state.heap.allocatedWords=s.heap.allocatedWords+7 ∧
    step.cost=read.bitOperations+checked.bitOperations+node.result.bitOperations+20*fee w := by
  unfold assembleFilterStepAt
  exact ⟨rfl,rfl,rfl,rfl,rfl,node.words_eq,rfl⟩

theorem filter_frame_charge (I : Instance) (b : Nat) (w : Nat)
    (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (n : Nat) (bound : n+1≤s.remaining)
    (step : FilterStep I b fit raw s) (tail : FilterExecution I b fit raw step.state n) :
    (assembleExecutionAt I b w width fit raw s n bound step tail).cost=
      step.cost+tail.cost+10*fee w := rfl

end Ohlc.RawFilter
