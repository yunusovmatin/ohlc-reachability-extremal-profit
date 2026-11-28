import ChargedGraph.Consumer
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Storage Bit Weighted Tropical Arena Frontend

/-- The earliest source-side repeat of the instance width can be avoided.
    Count and maximum scans retain the existing measured implementations. -/
def observeAt {q : Nat} (I : Instance) (large : 12<2^q)
    (fits : ∀ c∈I.bars,CandleFits q c) (room : (emptyHeap q).next+4*I.bars.length<2^q) :
    Action q (Word q × Int) :=
  let count := countInput q I.bars
  let stored := inputStage (emptyHeap q) large I.bars fits room
  let high := scanMaximum stored.result.heap large (4*count.value) stored.result.value I.first.H
  ⟨(stored.result.value,high.value),stored.result.heap,
    count.bitOperations+stored.result.bitOperations+high.bitOperations+12*fee q⟩

def observeCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (same : w=globalWidth I b) :
    Action (globalWidth I b) (Word (globalWidth I b) × Int) :=
  let out := observeAt I (same.symm ▸ global_large I b)
    (by subst w;exact input_price_fits I b fit) (by subst w;exact input_arena_room I b)
  cast (congrArg (fun q=>Action q (Word q × Int)) same) out

theorem observe_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b) :
    observeCached I b fit w same=observeInput I b fit := by
  subst w
  rfl

theorem observe_cached_bound (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b) :
    (observeCached I b fit w same).bitOperations≤(223*N I+22)*fee w ∧
      (observeCached I b fit w same).heap.allocatedWords=20*N I := by
  subst w
  rw [observe_cached_exact]
  exact ⟨observed_input_cost_raw I b fit,observed_input_words I b fit⟩

end Ohlc.ChargedGraph

