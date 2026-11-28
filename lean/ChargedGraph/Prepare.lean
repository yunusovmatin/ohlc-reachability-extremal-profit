import ChargedGraph.Finalise
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes

def executeCached (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) : StoredPreparation.State I b c × Nat :=
  let p := CandidateArena.prepareStored I b fit c
  let s := fromPrepared I b fit c p
  runCached I b fit w same p.packet.count.val p.dimension c pad neg s.remaining s (p.cost+32*fee w)

theorem execute_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    executeCached I b fit c pad neg w same=StoredPreparation.execute I b fit c pad neg := by
  subst w
  unfold executeCached StoredPreparation.execute
  dsimp only
  rw [run_cached_exact]

/-- Finish the actual prepared-query record from the cached-width loop.
    The inherited candidate producer is still used. -/
def prepareCached (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let loop := executeCached I b fit c pad neg w same
  let s := loop.1
  have room : s.heap.next+3<2^(globalWidth I b) := by
    change (executeCached I b fit c pad neg w same).1.heap.next+3<_
    rw [execute_cached_exact]
    exact execution_room I b fit c pad neg
  let rs := ranksCached I b fit w same s.heap s.header s.head (by omega)
  let out := assembleCached I b w same rs.heap s.header s.refs rs.value c pad neg (by
    dsimp only [rs]
    rw [ranks_cached_exact,ranks_next]
    exact room)
  ⟨out.value,out.heap,loop.2+rs.bitOperations+out.bitOperations+32*fee w⟩

theorem prepare_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    prepareCached I b fit c pad neg w same=StoredPreparation.prepare I b fit c pad neg := by
  subst w
  unfold prepareCached StoredPreparation.prepare
  dsimp only
  simp only [execute_cached_exact,ranks_cached_exact,assemble_cached_exact]

theorem prepare_cached_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let r := prepareCached I b fit c pad neg w same
    RepresentsQuery I b c pad neg r.heap r.value (queryPreparation I (buildCache I).value c pad neg).value := by
  dsimp only
  rw [prepare_cached_exact]
  exact prepare_rep I b fit c pad neg

end Ohlc.ChargedGraph


