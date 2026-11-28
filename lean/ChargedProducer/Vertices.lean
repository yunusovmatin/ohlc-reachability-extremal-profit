import ChargedProducer.Tape
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def rawFromCache (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit) :
    RawRun I b fit :=
  let context:=contextAt I b w width cache.heap cache.value
  let ceq := context_at_exact I b w width cache.heap cache.value
  have rep : ContextRep I cache.heap (global_large I b) context.value := by
    change ContextRep I cache.heap (global_large I b) (contextAt I b w width cache.heap cache.value).value
    rw [ceq]
    exact read_context_rep I cache.heap (global_large I b) cache.value (buildCache I).value
      (by rw [ce]; exact cache_rep_exact I b fit)

  let gen:=rawFromContext I b fit cache.heap context.value rep (by
    have count:=context_raw_count I cache.heap (global_large I b) context.value rep
    have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul] using vertex_quadratic_bound I
    have c : cache.heap.next≤52*N I+9 := by rw [ce]; exact cache_next_bound I b fit
    have cap:=vertex_arena_capacity I b
    have grow : N I+1≤(N I+1)^2 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
    rw [count]; omega)
  assembleRawRun I b fit cache ce context ceq rep gen

theorem raw_from_cache_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit) :
    rawFromCache I b fit w width cache ce=generateRaw I b fit := by
  subst cache
  subst w
  unfold rawFromCache generateRaw
  rfl

def canonicalFromVertices (I : Instance) (b : Nat) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b)))
    (pe : prior=executeVertices I b fit) :
    Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)) :=
  let dedup:=deduplicateInput I b fit prior pe
  (finishCanonical I b fit prior pe dedup).result

theorem canonical_from_vertices_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b)))
    (pe : prior=executeVertices I b fit) :
    canonicalFromVertices I b fit prior pe=executeCanonical I b fit := by
  subst prior
  unfold canonicalFromVertices executeCanonical canonicalRun
  rfl

def verticesCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (same : w=globalWidth I b) :
    Action (globalWidth I b) (FilteredResult (globalWidth I b)) :=
  (finishFiltered I b fit (rawFromCache I b fit w same (cacheCached I b fit w same)
    (cache_cached_exact I b fit w same))).result

theorem vertices_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) :
    verticesCached I b fit w same=executeVertices I b fit := by
  unfold verticesCached executeVertices filteredRun
  rw [raw_from_cache_exact]

def prepareObserved (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (w : Nat)
    (same : w=globalWidth I b) : CandidateArena.StoredPrepared I b fit c :=
  let ar := canonicalFromVertices I b fit (verticesCached I b fit w same) (vertices_cached_exact I b fit w same)
  let eq := canonical_from_vertices_exact I b fit _ (vertices_cached_exact I b fit w same)
  let p := getIndices ar.heap (global_large I b) ar.value.1
  fromHeaderAt I b fit w same c ar eq p rfl

theorem prepare_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (w : Nat)
    (same : w=globalWidth I b) :
    prepareObserved I b fit c w same=CandidateArena.prepareStored I b fit c := by
  have e := canonical_from_vertices_exact I b fit _ (vertices_cached_exact I b fit w same)
  unfold prepareObserved CandidateArena.prepareStored
  simp only [from_header_at_exact,e]

end Ohlc.ChargedProducer




