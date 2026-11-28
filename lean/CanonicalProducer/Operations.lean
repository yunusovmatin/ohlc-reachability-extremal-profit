import CanonicalProducer.Roots
set_option autoImplicit false
namespace Ohlc.CanonicalProducer
open Weighted Storage Bit Arena Preparation CanonicalArena CacheArena VertexArena
open Integration CandidateArena Loop ChargedGraph Continuation SingleQuery StoredNodes GuardedVerifier RecordStore

theorem canonical_store_contract (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) :
    let out := canonicalAt I b w width fit
    let p := out.result.value.2
    let filtered := RawFilter.verticesAt I b fit w width
    p.filtered=filtered.value.filtered ∧ p.cache=filtered.value.cache ∧
    IndexNode out.result.heap (global_large I b) out.result.value.1 p ∧
    VerticesRep out.result.heap (global_large I b) p.vertices (Bridge.vertices I) ∧
    VerticesRep out.result.heap (global_large I b) p.filtered (filteredList I) ∧
    CacheRep I out.result.heap (global_large I b) p.cache (buildCache I).value ∧
    p.count.val=(Bridge.vertices I).length ∧
    p.start.val=location I sourceVertex (sourceMem I) ∧
    p.live.val=location I (.terminal .live) (terminalMem I .live) ∧
    p.nonloss.val=location I (.terminal .nonloss) (terminalMem I .nonloss) ∧
    p.loss.val=location I (.terminal .loss) (terminalMem I .loss) ∧
    Extension filtered.heap out.result.heap ∧
    out.result.heap.next=filtered.heap.next+p.count.val+1 ∧
    out.result.heap.allocatedWords=filtered.heap.allocatedWords+7*p.count.val+10 ∧
    out.result.bitOperations≤4000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  dsimp only
  rw [RawFilter.vertices_at_exact]
  let out := canonicalAt I b w width fit
  refine ⟨out.filtered_eq,out.cache_eq,out.stored,out.represented,out.filtered_rep,out.cache_rep,
    out.count_eq,out.start_eq,out.live_eq,out.nonloss_eq,out.loss_eq,out.extended,?_,?_,out.charge⟩
  · change out.result.heap.next=(executeVertices I b fit).heap.next+out.result.value.2.count.val+1
    rw [out.count_eq]
    exact out.next_exact
  · change out.result.heap.allocatedWords=(executeVertices I b fit).heap.allocatedWords+7*out.result.value.2.count.val+10
    rw [out.count_eq]
    exact out.words_exact

theorem canonical_assembly_charge (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b)))
    (eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount)
    (idx : IndexRun I b dedup.result.heap dedup.result.value.1 dedup.result.value.2
      prior.value.cache prior.value.filtered) :
    (assembleCanonicalAt I b w width fit prior eq dedup idx).result.bitOperations =
      prior.bitOperations+dedup.result.bitOperations+idx.result.bitOperations+40*fee w := rfl

theorem producer_assembly_charge (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (c : Component)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (fe : front=executeCanonical I b fit) (header : BitWork (IndexPacket (globalWidth I b)))
    (he : header=getIndices front.heap (global_large I b) front.value.1)
    (prod : ProducedFrom I b c (buildCache I).value front.heap header.value.cache)
    (dim : Dimension (globalWidth I b) header.value.count.val)
    (seed : InitialStage prod.result.heap dim) :
    (assembleStoredAt I b w width fit c front fe header he prod dim seed).cost =
      front.bitOperations+header.bitOperations+prod.result.bitOperations+seed.result.bitOperations+64*fee w := rfl

end Ohlc.CanonicalProducer
