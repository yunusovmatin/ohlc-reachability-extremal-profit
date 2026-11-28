import PostShape.Complete
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier RecordStore
open Continuation SingleQuery StoredNodes WitnessCertificate

/-- Heap word history of the selected call schedule. This is a specification
    of owned store blocks. The query entry does not reexecute it. -/
def queryArenaHistory (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1)) : Nat :=
  let cfg := configuration I b
  let width := configuration_value I b
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let observed := CanonicalProducer.prepareForShape I b fit id h cfg.value width
  let graph := CanonicalProducer.prepareObservedGraph I b fit c true neg cfg.value width
  let initial := graph.heap.allocatedWords+5
  if gate : observed.passes=true then
    let dim := (of_decide_eq_true gate).1.trans (by
      change (CanonicalProducer.metadataObserved I b fit id cfg.value width).value.count.val=_
      rw [CanonicalProducer.metadata_observed_exact]
      exact (metadata_values I b fit id).1)
    let data := graphInputAt I b cfg.value width fit c neg
    let pool := copyQuery x base h backed space (widened_large (global_large I b))
    let nodes := configuredNodesAt I b fit id x base h dim backed space
    let wordHistory := data.order.heap.allocatedWords+data.candidates.state.heap.allocatedWords+
      pool.heap.allocatedWords
    let final := if nodes.value.accepted then
      let score := numericFrom I b cfg.value width fit c neg graph
        (CanonicalProducer.prepare_observed_graph_exact I b fit c true neg cfg.value width)
      score.heap.allocatedWords+pool.heap.allocatedWords
      else 0
    initial+wordHistory+final
  else initial

attribute [local irreducible] CanonicalProducer.prepareObservedGraph CanonicalProducer.prepareForShape
attribute [local irreducible] graphInputAt configuredNodesAt numericFrom copyQuery

theorem query_arena_history_bound (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a) :
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    queryArenaHistory I b fit id x base a.hdr backed space≤1000000*(scale I b x)^7 := by
  dsimp only
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let q := (configuration I b).value
  let width := configuration_value I b
  let s := scale I b x
  let A := N I+1
  let k := Total.ceilLog2 (I.params.K+1)
  have pos := scale_positive I b x
  have aS : A≤s := by unfold A s scale; omega
  have mS : x.words.size≤s := by unfold s scale;omega
  have s5 := raise_pow pos (show 5≤7 by decide)
  have s4 := raise_pow pos (show 4≤7 by decide)
  have s3 := raise_pow pos (show 3≤7 by decide)
  have s2 := raise_pow pos (show 2≤7 by decide)
  have s1 := raise_pow pos (show 1≤7 by decide)
  change 1≤s at pos
  change s^5≤s^7 at s5
  change s^4≤s^7 at s4
  change s^3≤s^7 at s3
  change s^2≤s^7 at s2
  change s^1≤s^7 at s1
  have basePow : A^5≤s^7 := Nat.le_trans (Nat.pow_le_pow_left aS 5) s5
  have candPow : A^3≤s^7 := Nat.le_trans (Nat.pow_le_pow_left aS 3) s3
  have kS : k+1≤s := by
    have lo : k≤combinedWidth I b := by unfold k combinedWidth;omega
    have hi := NodePass.original_word_covers_front I b
    unfold s scale
    omega
  have numPow : A^6*(k+1)≤s^7 := by
    rw [Nat.pow_succ]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left aS 6) kS
  have n2 : (Bridge.vertices I).length≤32*s^2 :=
    Nat.le_trans (CanonicalArena.canonical_size I) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left aS 2))
  have n4 := Nat.pow_le_pow_left n2 2
  rw [Nat.mul_pow,←Nat.pow_mul] at n4
  change (Bridge.vertices I).length^2≤1024*s^4 at n4
  have counts : (Bridge.vertices I).length+(Bridge.vertices I).length^2≤1056*s^7 := by omega
  have h0 := (CanonicalProducer.preparation_root I b fit c true neg q width).2.2.2.2.2.1
  change (CanonicalProducer.prepareObservedGraph I b fit c true neg q width).heap.allocatedWords≤171000*A^5 at h0
  have stored := pool_exact_history x base a.hdr (physically_backed here)
    (pool_space x trusted base _ (physically_backed here)) (widened_large (global_large I b))
  have phys := stored.2.2.2
  have unbounded := (score_store I b fit id q width).2.2.1
  change _≤400000*A^6*(k+1) at unbounded
  rw [Nat.mul_assoc] at unbounded
  have numericalBound := Nat.le_trans unbounded (Nat.mul_le_mul_left 400000 numPow)
  have first := Nat.le_trans h0 (Nat.mul_le_mul_left 171000 basePow)
  have mBound : x.words.size≤s^7 := by
    exact Nat.le_trans mS (by simpa only [Nat.pow_one] using s1)
  have one : 1≤s^7 := Nat.one_le_pow _ _ (by omega)
  change queryArenaHistory I b fit id x base a.hdr _ _≤1000000*s^7
  unfold queryArenaHistory
  dsimp only
  generalize hg : (CanonicalProducer.prepareObservedGraph I b fit (TenStore.componentAt id)
    true (TenStore.signAt id) (configuration I b).value (configuration_value I b)).heap.allocatedWords=g
  have gr : g≤171000*s^7 := hg ▸ first
  split
  · rename_i passed
    have facts := query_header_facts (widened_large (global_large I b)) id _ _ a here.choose_spec
    have h : (CanonicalProducer.prepareForShape I b fit id a.hdr q width).passes=true := passed
    have sh := (CanonicalProducer.shape_handoff_exact I b fit id a facts q width).mp h
    have cb := callback_stores I b fit id x trusted base a here sh
    obtain ⟨_,orderWords,_,candidateWords,_,_⟩ := cb
    change _≤171000*A^5+4*((Bridge.vertices I).length+(Bridge.vertices I).length^2) at orderWords
    change _≤18000*A^3 at candidateWords
    have o : (graphInputAt I b (configuration I b).value (configuration_value I b) fit
        (TenStore.componentAt id) (TenStore.signAt id)).order.heap.allocatedWords≤175224*s^7 := by omega
    have ct : (graphInputAt I b (configuration I b).value (configuration_value I b) fit
        (TenStore.componentAt id) (TenStore.signAt id)).candidates.state.heap.allocatedWords≤18000*s^7 := by omega
    have poolBound : (copyQuery x base a.hdr (physically_backed here)
        (pool_space x trusted base _ (physically_backed here))
        (widened_large (global_large I b))).heap.allocatedWords≤s^7 := Nat.le_trans phys mBound
    split
    · refine Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gr (Nat.le_refl 5))
        (Nat.add_le_add (Nat.add_le_add o ct) poolBound)) (Nat.add_le_add numericalBound poolBound)) (by omega)
    · exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add gr (Nat.le_refl 5))
        (Nat.add_le_add (Nat.add_le_add o ct) poolBound)) (Nat.le_refl 0)) (by omega)
  · omega

end Ohlc.PostShape
