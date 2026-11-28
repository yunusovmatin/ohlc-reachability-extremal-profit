import CanonicalProducer.Entry
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CanonicalProducer
open Weighted Tropical Preparation Arithmetic Bit Storage Arena VertexArena CacheArena CanonicalArena Integration
open StoredPreparation StoredNodes ChargedGraph CompleteVerifier GuardedVerifier SingleQuery WitnessCertificate

theorem producer_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (w : Nat) (width : w=globalWidth I b) :
    let front := canonicalAt I b w width fit
    let p := prepareObserved I b fit c w width
    p=CandidateArena.prepareStored I b fit c ∧
    IndexNode p.state.heap (global_large I b) p.indexRef p.packet ∧
    CacheRep I p.state.heap (global_large I b) p.packet.cache (buildCache I).value ∧
    VerticesRep p.state.heap (global_large I b) p.packet.vertices (Bridge.vertices I) ∧
    CodesRep p.state.heap (global_large I b) p.state.ptr (CandidateArena.reference I c) ∧
    PairRep p.state.heap p.state.refs p.dimension (Scatter.empty p.packet.count.val) ∧
    p.state.remaining=(CandidateArena.reference I c).length ∧
    p.state.remaining≤1401*(N I+1)^3 ∧
    p.packet.count.val≤32*(N I+1)^2 ∧
    Extension front.result.heap p.state.heap ∧
    p.state.heap.next<2^w ∧
    p.state.heap.allocatedWords=front.result.heap.allocatedWords+
      11*p.state.remaining+4*p.packet.count.val+6 ∧
    p.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    p.cost≤400000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  dsimp only
  let p := prepareObserved I b fit c w width
  have limit : 10000*(N I+1)^3<2^w := by
    rw [congrArg (fun t : Nat => 2^t) width]
    exact global_cubic_capacity I b
  have next := p.next_le
  have count : p.state.remaining≤1401*(N I+1)^3 := by
    change (prepareObserved I b fit c w width).state.remaining≤_
    rw [prepare_observed_exact]
    exact prepared_count I b fit c
  have front := canonical_at_exact I b w width fit
  have history := p.words_eq
  rw [←p.count_eq] at history
  refine ⟨prepare_observed_exact I b fit c w width,p.index_rep,p.cache_rep,p.vertices_rep,p.codes,
    p.matrices,p.count_eq,count,?_,?_,?_,?_,p.words_le,p.charge⟩
  · exact Nat.le_trans (Nat.le_of_eq p.vertex_count) (canonical_size I)
  · rw [front]
    exact p.extended
  · change p.state.heap.next<_
    omega
  · rw [front]
    exact history

/-- The actual consumer receives the canonical producer's complete tape. -/
theorem installed_consumer (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (width : w=globalWidth I b) :
    let p := prepareObserved I b fit c w width
    let s := fromPrepared I b fit c p
    let run := runCached I b fit w width p.packet.count.val p.dimension c pad neg s.remaining s 0
    run.1.remaining=0 ∧ Extension s.heap run.1.heap ∧
    run.1.heap.allocatedWords≤s.heap.allocatedWords+151308*(N I+1)^5 ∧
    run.2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  dsimp only
  rw [prepare_observed_exact]
  exact prepared_loop_contract I b fit c pad neg w width

theorem preparation_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (width : w=globalWidth I b) :
    let out := prepareObservedGraph I b fit c pad neg w width
    out=StoredPreparation.prepare I b fit c pad neg ∧
    RepresentsQuery I b c pad neg out.heap out.value (queryPreparation I (buildCache I).value c pad neg).value ∧
    out.value.val<out.heap.next ∧ out.heap.next≤6300*(N I+1)^3 ∧ out.heap.next<2^w ∧
    out.heap.allocatedWords≤171000*(N I+1)^5 ∧
    out.heap.allocatedWords*w≤13680000*(N I+1)^5*combinedWidth I b ∧
    (∀ a : Address (globalWidth I b), decodeAddress (globalWidth I b) (encodeAddress a).1
      (encodeAddress a).2=some a ∧
      natWidth (encodeAddress a).1+natWidth (encodeAddress a).2≤160*combinedWidth I b) ∧
    out.bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  subst w
  dsimp only
  rw [prepare_observed_graph_exact]
  exact ⟨rfl,complete_preparation_root I b fit c pad neg⟩

theorem parser_fee_bound (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) :
    fee (parserWidth (w+1))≤150000000*(combinedWidth I b)^2 := by
  let L := combinedWidth I b
  have positive : 1≤L := by
    have count := count_log_positive I
    unfold L combinedWidth
    omega
  have wbound : w≤80*L := width.symm ▸ global_width_linear I b
  have small : parserWidth (w+1)+3≤256*L := by
    unfold parserWidth
    omega
  have square := Nat.mul_le_mul small small
  have scaled := Nat.mul_le_mul_left 2048 square
  change fee (parserWidth (w+1))≤150000000*L^2
  calc
    _ ≤ 2048*((256*L)*(256*L)) := by simpa only [fee,Nat.pow_two] using scaled
    _ = 134217728*L^2 := by
      rw [←Nat.pow_two,Nat.mul_pow,←Nat.mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (by decide)

theorem metadata_prefix_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (w : Nat) (width : w=globalWidth I b) :
    (metadataObserved I b fit id w width).bitOperations+128*fee (parserWidth (w+1))≤
      61000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  rw [metadata_observed_exact]
  have m := metadata_cost I b fit id
  have e := Nat.mul_le_mul_left 105 (global_fee_linear I b)
  have p := Nat.mul_le_mul_left 128 (parser_fee_bound I b w width)
  have one : 1≤(N I+1)^5 := Nat.one_le_pow _ _ (by omega)
  have z := Nat.mul_le_mul_right ((combinedWidth I b)^2) one
  simp only [Nat.mul_assoc,Nat.one_mul] at m e p z ⊢
  omega

theorem installed_shape_rejection (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (hdr : QueryHeader (globalWidth I b+1))
    (backed : advance base hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1))
    (w : Nat) (width : w=globalWidth I b)
    (reject : shapeGate hdr (metadataObserved I b fit id w width).value≠true) :
    headerObserved I b fit id x base hdr backed space w width =
      ⟨none,(metadataObserved I b fit id w width).bitOperations+128*fee (parserWidth (w+1))⟩ := by
  unfold headerObserved prepareForShape
  exact dif_neg reject


theorem prepare_for_shape_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (hdr : QueryHeader (globalWidth I b+1))
    (w : Nat) (width : w=globalWidth I b) :
    let out := prepareForShape I b fit id hdr w width
    out.metadata=CompleteVerifier.metadata I b fit id ∧
    out.passes=shapeGate hdr (CompleteVerifier.metadata I b fit id).value ∧
    out.prefixCharge≤61000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have e := metadata_observed_exact I b fit id w width
  exact ⟨e,congrArg (fun m : BitWork (Meta (globalWidth I b)) => shapeGate hdr m.value) e,metadata_prefix_cost I b fit id w width⟩

theorem configured_width_cost (I : Instance) (b : Nat) :
    (configuration I b).bitOperations≤105000000000*(N I+1)*(combinedWidth I b)^3 := by
  let A := N I+1
  let L := combinedWidth I b
  let q := globalWidth I b
  have oneA : 1≤A := by unfold A; omega
  have oneL : 1≤L := by
    have a := count_log_positive I
    unfold L combinedWidth
    omega
  have wlim : q≤80*L := global_width_linear I b
  have size : q+1+3≤parserWidth (q+1)+3 := by unfold parserWidth; omega
  have access : fee (q+1)≤150000000*L^2 :=
    Nat.le_trans
      (by simpa only [fee,Nat.pow_two] using Nat.mul_le_mul_left 2048 (Nat.mul_le_mul size size))
      (parser_fee_bound I b q rfl)
  have a : A≤A*L := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left A oneL
  have l : L≤A*L := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right L oneA
  have stages : 2*A+8*(q+1)+48≤700*(A*L) := by omega
  calc
    _ ≤ (2*A+8*(q+1)+48)*fee (q+1) := configuration_cost I b
    _ ≤ (700*(A*L))*(150000000*L^2) := Nat.mul_le_mul stages access
    _ = 105000000000*A*L^3 := by
      calc
        _ = (700*150000000)*A*(L*L^2) := by ac_rfl
        _ = _ := by rw [←Nat.pow_succ']

/-- Includes the once-per-entry charged configuration. Directory preflight
    and the post-shape callbacks have their own execution boundary. -/
theorem configured_preparation_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (hdr : QueryHeader (globalWidth I b+1)) :
    let q := configuration I b
    q.bitOperations+(prepareForShape I b fit id hdr q.value (configuration_value I b)).prefixCharge≤
      62000000000000000*(N I+1)^5*(combinedWidth I b)^3 := by
  let A := N I+1
  let L := combinedWidth I b
  have positive : 0<L := by
    have a := count_log_positive I
    unfold L combinedWidth
    omega
  have a1 : A≤A^5 := by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0<A by unfold A;omega) (by decide : 1≤5))
  have p2 : L^2≤L^3 := Nat.pow_le_pow_right positive (by decide)
  have c := Nat.le_trans (configured_width_cost I b)
    (Nat.mul_le_mul_right (L^3) (Nat.mul_le_mul_left 105000000000 a1))
  have p := Nat.le_trans
    (metadata_prefix_cost I b fit id (configuration I b).value (configuration_value I b))
    (Nat.mul_le_mul_left (61000000000000000*A^5) p2)
  change (configuration I b).bitOperations+
    ((metadataObserved I b fit id (configuration I b).value (configuration_value I b)).bitOperations+
      128*fee (parserWidth ((configuration I b).value+1)))≤62000000000000000*A^5*L^3
  simp only [Nat.mul_assoc] at c p ⊢
  omega


end Ohlc.CanonicalProducer

