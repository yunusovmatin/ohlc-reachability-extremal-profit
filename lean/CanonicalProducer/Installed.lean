import CanonicalProducer.Boundary
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 8192
namespace Ohlc.CanonicalProducer
open Weighted Storage Bit Arena Tropical Continuation StoredNodes GuardedVerifier RecordStore
open CompleteVerifier StoredPreparation Preparation Arithmetic CacheArena ChargedGraph WitnessCertificate

attribute [local irreducible] prepareObserved prepareObservedGraph prepareForShape readObserved
attribute [local irreducible] configuration runCached fromPrepared

/-- The installed preparation, its stored tape, the cached consumer and the
    exact query entry at the boundary before verifier callbacks. -/
theorem installed_preparation_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (hdr : QueryHeader (globalWidth I b+1))
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (directory : Bank (parserWidth (globalWidth I b+1)) 166) :
    let q := configuration I b
    let w := q.value
    let same := configuration_value I b
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let p := prepareObserved I b fit c w same
    let s := fromPrepared I b fit c p
    let tape := runCached I b fit w same p.packet.count.val p.dimension c true neg s.remaining s 0
    let graph := prepareObservedGraph I b fit c true neg w same
    let shape := prepareForShape I b fit id hdr w same
    p=CandidateArena.prepareStored I b fit c ∧
    CodesRep p.state.heap (global_large I b) p.state.ptr (CandidateArena.reference I c) ∧
    p.state.remaining≤1401*(N I+1)^3 ∧
    p.cost≤400000000000000*(N I+1)^4*(combinedWidth I b)^2 ∧
    tape.1.remaining=0 ∧ Extension s.heap tape.1.heap ∧
    graph=StoredPreparation.prepare I b fit c true neg ∧
    RepresentsQuery I b c true neg graph.heap graph.value
      (queryPreparation I (buildCache I).value c true neg).value ∧
    graph.value.val<graph.heap.next ∧ graph.heap.next<2^w ∧
    graph.heap.allocatedWords≤171000*(N I+1)^5 ∧
    graph.bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 ∧
    shape.metadata=CompleteVerifier.metadata I b fit id ∧
    shape.passes=shapeGate hdr (CompleteVerifier.metadata I b fit id).value ∧
    q.bitOperations+shape.prefixCharge≤62000000000000000*(N I+1)^5*(combinedWidth I b)^3 ∧
    readObserved I b fit id x H directory=ChargedGraph.readCached I b fit id x H directory := by
  dsimp only
  let w := (configuration I b).value
  let same := configuration_value I b
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  obtain ⟨pEq,_,_,_,codes,_,_,count,_,_,_,_,_,pCost⟩ := producer_root I b fit c w same
  obtain ⟨empty,ext,_,_⟩ := installed_consumer I b fit c true neg w same
  obtain ⟨gEq,gRep,gLive,_,gAddr,gWords,_,_,gCost⟩ := preparation_root I b fit c true neg w same
  obtain ⟨metaEq,shape, _⟩ := prepare_for_shape_root I b fit id hdr w same
  exact ⟨pEq,codes,count,pCost,empty,ext,gEq,gRep,gLive,gAddr,gWords,gCost,metaEq,shape,
    configured_preparation_cost I b fit id hdr,read_observed_cached_exact I b fit id x H directory⟩

end Ohlc.CanonicalProducer


