import CanonicalProducer.Producer
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CanonicalProducer
open ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes ChargedGraph

def executeObserved (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) : StoredPreparation.State I b c × Nat :=
  let p := prepareObserved I b fit c w same
  let s := fromPrepared I b fit c p
  runCached I b fit w same p.packet.count.val p.dimension c pad neg s.remaining s (p.cost+32*fee w)

theorem execute_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    executeObserved I b fit c pad neg w same=StoredPreparation.execute I b fit c pad neg := by
  subst w
  unfold executeObserved StoredPreparation.execute
  dsimp only
  simp only [run_cached_exact,prepare_observed_exact]

/-- Finish the actual prepared-query record from the cached-width loop.
    The stored candidate producer starts with the configured observer. -/
def prepareObservedGraph (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let loop := executeObserved I b fit c pad neg w same
  let s := loop.1
  have room : s.heap.next+3<2^(globalWidth I b) := by
    change (executeObserved I b fit c pad neg w same).1.heap.next+3<_
    rw [execute_observed_exact]
    exact execution_room I b fit c pad neg
  let rs := ranksCached I b fit w same s.heap s.header s.head (by omega)
  let out := assembleCached I b w same rs.heap s.header s.refs rs.value c pad neg (by
    dsimp only [rs]
    rw [ranks_cached_exact,ranks_next]
    exact room)
  ⟨out.value,out.heap,loop.2+rs.bitOperations+out.bitOperations+32*fee w⟩

theorem prepare_observed_graph_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    prepareObservedGraph I b fit c pad neg w same=StoredPreparation.prepare I b fit c pad neg := by
  subst w
  unfold prepareObservedGraph StoredPreparation.prepare
  dsimp only
  simp only [execute_observed_exact,ranks_cached_exact,assemble_cached_exact]

theorem prepare_observed_graph_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let r := prepareObservedGraph I b fit c pad neg w same
    RepresentsQuery I b c pad neg r.heap r.value (queryPreparation I (buildCache I).value c pad neg).value := by
  dsimp only
  rw [prepare_observed_graph_exact]
  exact prepare_rep I b fit c pad neg

end Ohlc.CanonicalProducer
