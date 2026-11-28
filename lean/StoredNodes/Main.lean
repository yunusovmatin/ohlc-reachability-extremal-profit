import StoredNodes.Validation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput actualOrder StoredPreparation.prepare

/-- Original guarded input, successful packed query and the existing shape.
    No typed cells, ranks, keys or graph result are supplied to the executable. -/
theorem stored_node_pass_root (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id (x.words.toList.drop base)=some (a,rest))
    (shape : QueryShape I (widened_large (global_large I b)) id a) :
    let q := globalWidth I b
    let w := q+1
    let p := headerCount a.hdr
    let n := (Bridge.vertices I).length
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let d := a.hdr.stages.val
    let large := widened_large (global_large I b)
    let backed : base+15+22*p≤x.words.size := by
      change base+15+22*headerCount a.hdr≤x.words.size
      rw [←shape_header_count I _ id a shape]
      exact pool_backed x.words base _ id a rest parsed
    let space := pool_space x trusted base p backed
    let pool := copyQuery x base a.hdr backed space large
    let g := graphInput I b fit c neg
    let cand := g.candidates
    let step := selectedStep I b id a shape g.order (input_order_valid I b fit c neg)
    let run := fromPhysical I b fit id x base a shape backed space
    WirePool pool.heap pool.value p space (a.cells.flatMap slotFields) ∧
    pool.heap.next=2 ∧ pool.heap.allocatedWords=22*p+2 ∧
    g.order.heap.next<2^q ∧ g.order.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) ∧
    cand.state.heap.next<2^q ∧ cand.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    HeaderReady I b cand.state.heap cand.indexRef ∧ CodesRep cand.state.heap (global_large I b) cand.state.ptr (reference I c) ∧
    (∀ i : Bridge.Index I, (readRank g.order.heap g.ranks (global_dimension I b n (CanonicalArena.canonical_size I)) i).value.val=zeroRank I i) ∧
    (∃ last cost, last.val=p ∧ Emits step d (zeroWord (parserWidth w)) (decodedKeys I d) last cost) ∧
    run.bitOperations≤200000000000000000*(N I+1+w+x.words.size+1)^7 ∧
    ∃ cells : List (Cell n),
      decodeCells large n d a.cells=some cells ∧ cells.length=p ∧
      run.value.accepted=checkDecodedNodes I c true neg d cells ∧
      run.value.accepted=(frontNodes I b c true neg w d cells).value ∧
      run.value.visited=visitedBy (keyResult I c true neg d cells) (decodedKeys I d) ∧
      (run.value.accepted=true → run.value.visited=p) ∧
      (∀ j, j<run.value.visited → ((decodedKeys I d).take j).all (keyResult I c true neg d cells)=true) ∧
      (run.value.accepted=false →
        ((decodedKeys I d).map (keyResult I c true neg d cells))[run.value.visited-1]?=some false) ∧
      ∀ k : Ref n, (poolLookup pool.heap pool.value space large d k).value=decodedLookup d cells k := by
  dsimp only
  let w := globalWidth I b+1
  let d := a.hdr.stages.val
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let n := (Bridge.vertices I).length
  let g := graphInput I b fit c neg
  let cand := g.candidates
  obtain ⟨cells,decoded⟩ := parsed_decodes I _ id _ rest a parsed shape
  obtain ⟨rep,poolAddr,poolSize,_,cellLen,_,_,look⟩ :=
    validated_pool_root I _ id x trusted base a rest parsed shape cells decoded
  have value := nodes_refine I b fit id x trusted base a rest parsed shape cells decoded
  dsimp only at value
  have storedRanks := selected_ranks I b fit c neg
  have rankSpace := actual_rank_retained I b fit c neg
  have ord : g.order=actualOrder I b fit c neg := graph_input_order I b fit c neg
  have ordAddr : g.order.heap.next<2^(globalWidth I b) := by rw [ord]; exact rankSpace.2.1
  have ordWords : g.order.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) := by
    rw [ord]
    exact rankSpace.2.2.1
  have candAddr : cand.state.heap.next<2^(globalWidth I b) := by
    have h := cand.next_le
    have cap := global_cubic_capacity I b
    omega
  obtain ⟨_,last,cost,trace,lastEq,_⟩ :=
    selected_trace I b fit id a shape (x.words.toList.drop base) rest parsed g.order ord (input_order_valid I b fit c neg)
  have order := (actual_keys_value I (parserWidth w) d).trans (keys_match I d)
  rw [order] at trace
  have bound := complete_bound I b fit id x trusted base a rest parsed shape cells decoded
  have typed : (frontNodes I b c true neg w d cells).value=checkDecodedNodes I c true neg d cells :=
    (parsed_node_pass I b fit id a shape cells decoded).1
  exact ⟨rep,poolAddr,poolSize,ordAddr,ordWords,candAddr,cand.words_le,candidate_ready I b fit c cand,
    cand.codes,storedRanks,⟨last,cost,lastEq,trace⟩,bound,cells,decoded,cellLen,value.1,
    value.1.trans typed.symm,value.2.1,value.2.2.1,
    fun j h => accepted_prefix _ _ j (by rwa [←value.2.1]),
    fun bad => by
      rw [value.2.1]
      exact rejected_at_last_visit _ _ (value.1.symm.trans bad),
    look⟩

end Ohlc.StoredNodes

