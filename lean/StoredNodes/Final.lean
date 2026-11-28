import StoredNodes.Configured
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput actualOrder StoredPreparation.prepare

theorem configuration_polynomial (I : Instance) (b m : Nat) :
    (configuration I b).bitOperations≤30408704*(N I+1+(globalWidth I b+1)+m+1)^3 := by
  let w := globalWidth I b+1
  let s := N I+1+w+m+1
  have f : fee w≤524288*s^2 :=
    Nat.le_trans (parser_fee_mono w) (fee_bound w s (by dsimp only [s];omega))
  have coef : 2*(N I+1)+8*w+48≤58*s := by dsimp only [s]; omega
  have bound := configuration_cost I b
  refine Nat.le_trans bound (Nat.le_trans (Nat.mul_le_mul coef f) (Nat.le_of_eq ?_))
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ']

/-- The exported verifier-node pass. The packed image and decoded cells in
    the statement specify the meaning of the physical input. The executable
    reads the header and raw array, and never takes the decoded list. -/
theorem configured_node_pass_root (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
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
    let run := storedNodeCheck I b fit id x base a shape backed space
    WirePool pool.heap pool.value p space (a.cells.flatMap slotFields) ∧
    pool.heap.next=2 ∧ pool.heap.allocatedWords=22*p+2 ∧
    g.order.heap.next<2^q ∧ g.order.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) ∧
    cand.state.heap.next<2^q ∧ cand.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    HeaderReady I b cand.state.heap cand.indexRef ∧ CodesRep cand.state.heap (global_large I b) cand.state.ptr (reference I c) ∧
    (∀ i : Bridge.Index I, (readRank g.order.heap g.ranks (global_dimension I b n (CanonicalArena.canonical_size I)) i).value.val=zeroRank I i) ∧
    (∃ last cost, last.val=p ∧ Emits step d (zeroWord (parserWidth w)) (decodedKeys I d) last cost) ∧
    run.bitOperations≤300000000000000000*(N I+1+w+x.words.size+1)^7 ∧
    ∃ cells : List (Cell n),
      decodeCells large n d a.cells=some cells ∧ cells.length=p ∧
      run.value.accepted=checkDecodedNodes I c true neg d cells ∧
      run.value.accepted=(frontNodes I b c true neg w d cells).value ∧
      run.value.visited=visitedBy (keyResult I c true neg d cells) (decodedKeys I d) ∧
      (run.value.accepted=true → run.value.visited=p) ∧
      (∀ j, j<run.value.visited → ((decodedKeys I d).take j).all (keyResult I c true neg d cells)=true) ∧
      (run.value.accepted=false →
        ((decodedKeys I d).map (keyResult I c true neg d cells))[run.value.visited-1]?=some false) ∧
      (∀ k : Ref n, (poolLookup pool.heap pool.value space large d k).value=decodedLookup d cells k) ∧
      (∀ k node, decodedLookup d cells k=some (some node) →
        NodeFits w node ∧ InstructionStages d node.instruction) := by
  dsimp only
  rw [stored_node_check_value,stored_node_check_cost]
  obtain ⟨pool,addr,words,graph,gwords,caddr,cwords,ready,codes,rank,trace,charge,cells,
    decoded,len,value,typed,visits,accepted,precheck,rejected,look⟩ :=
    stored_node_pass_root I b fit id x trusted base a rest parsed shape
  refine ⟨pool,addr,words,graph,gwords,caddr,cwords,ready,codes,rank,trace,?_,cells,decoded,
    len,value,typed,visits,accepted,precheck,rejected,look,?_⟩
  · let s := N I+1+(globalWidth I b+1)+x.words.size+1
    have front := configuration_polynomial I b x.words.size
    have grows := raise_pow (show 1≤s by dsimp only [s];omega) (show 3≤7 by decide)
    change _≤200000000000000000*s^7 at charge
    change _≤30408704*s^3 at front
    change _≤300000000000000000*s^7
    omega
  · exact look_present_fits _ a.cells cells decoded

end Ohlc.StoredNodes

