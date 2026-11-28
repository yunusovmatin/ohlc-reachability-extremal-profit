import PostShape.Costs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1250000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier
open SingleQuery StoredNodes WitnessCertificate PowerStore RankedStore StoredPreparation

theorem pool_exact_history {w : Nat} (x : External w) (base : Nat) (h : QueryHeader w)
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^w) (large : 12<2^w) :
    let pool := copyQuery x base h backed space large
    pool.heap.next=2 ∧ pool.heap.allocatedWords=22*headerCount h+2 ∧
      pool.value.val<pool.heap.next ∧ pool.heap.allocatedWords≤x.words.size := by
  unfold advance at backed
  unfold copyQuery copyPool
  dsimp only
  have n := allocate_next (emptyHeap w) (⟨1,by omega⟩ : Word w) (22*headerCount h) space (by change 2<2^w;omega)
    (fun i => let r := arrayWord x.words ⟨base+15+i.val,by have z:=i.isLt;omega⟩
              ⟨r.value,r.bitOperations+8*fee w⟩)
  have count := allocate_words (emptyHeap w) (⟨1,by omega⟩ : Word w) (22*headerCount h) space (by change 2<2^w;omega)
    (fun i => let r := arrayWord x.words ⟨base+15+i.val,by have z:=i.isLt;omega⟩
              ⟨r.value,r.bitOperations+8*fee w⟩)
  have id := allocate_id (emptyHeap w) (⟨1,by omega⟩ : Word w) (22*headerCount h) space (by change 2<2^w;omega)
    (fun i => let r := arrayWord x.words ⟨base+15+i.val,by have z:=i.isLt;omega⟩
              ⟨r.value,r.bitOperations+8*fee w⟩)
  refine ⟨n,count.trans (by change 0+22*headerCount h+2=_; simp),?_,?_⟩
  · rw [id,n]
    change 1<2
    decide
  · rw [count]
    change 0+22*headerCount h+2≤_
    omega

theorem callback_stores (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (shape : QueryShape I (widened_large (global_large I b)) id a) :
    let q := configuration I b
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let graph := graphInputAt I b q.value (configuration_value I b) fit c neg
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    let nodes := configuredNodesAt I b fit id x base a.hdr shape.2.1 backed space
    let n := (Bridge.vertices I).length
    graph.order.heap.next<2^(globalWidth I b) ∧
    graph.order.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) ∧
    graph.candidates.state.heap.next<2^(globalWidth I b) ∧
    graph.candidates.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    nodes.bitOperations≤300000000000000000*(scale I b x)^7 ∧
    ∃ cells,
      decodeCells (widened_large (global_large I b)) n a.hdr.stages.val a.cells=some cells ∧
      nodes.value.accepted=checkDecodedNodes I c true neg a.hdr.stages.val cells := by
  obtain ⟨rest,parsed⟩ := here
  dsimp only
  rw [graph_input_at_exact,configured_nodes_at_exact]
  rw [configured_header_nodes_exact I b fit id x base a shape]
  have h := configured_node_pass_root I b fit id x trusted base a rest parsed shape
  dsimp only at h
  obtain ⟨_,_,_,oAddr,oHist,cAddr,cHist,_,_,_,_,cost,cells,decoded,_,accept, _⟩ := h
  exact ⟨oAddr,oHist,cAddr,cHist,cost,cells,decoded,accept⟩

theorem score_store (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (q : Nat) (width : q=globalWidth I b) :
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let prep := CanonicalProducer.prepareObservedGraph I b fit c true neg q width
    let score := numericFrom I b q width fit c neg prep
      (CanonicalProducer.prepare_observed_graph_exact I b fit c true neg q width)
    Extension prep.heap score.heap ∧ score.heap.next<2^q ∧
    score.heap.allocatedWords≤400000*(N I+1)^6*(Total.ceilLog2 (I.params.K+1)+1) ∧
    wordWidth score.value≤q+3 ∧ score.value=(scoreWork I b fit id).value := by
  subst q
  dsimp only
  rw [numeric_from_exact,CanonicalProducer.prepare_observed_graph_exact]
  have m := complete_one_query_numerical_root I b fit (TenStore.componentAt id) (TenStore.signAt id)
  dsimp only at m
  obtain ⟨value,extension,_,addr,words,_,_,wd,_,_,_,_⟩ := m
  exact ⟨extension,addr,words,wd,rfl⟩

end Ohlc.PostShape

