import StoredKeys.ActualCost
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore StoredPreparation
attribute [local irreducible] Bridge.vertices actualOrder StoredPreparation.prepare

/-- The caller runs the checked preparation and stored sort once, then pulls
    from headerStep on the retained heap. The trace is a proposition. -/
theorem actual_stream_root (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (words rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id words=some (a,rest)) :
    let w := globalWidth I b+1
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let prep := StoredPreparation.prepare I b fit c true neg
    let out := actualOrder I b fit c neg
    let n := (Bridge.vertices I).length
    let dim := global_dimension I b n (CanonicalArena.canonical_size I)
    let labs := (loadPrepared prep.heap prep.value (record_space I b)).value.labels
    let valid : Valid out.heap (global_large I b) dim out.value n := ⟨_,by rw [sort_length,List.length_finRange],
      actual_sorted_zero I b fit c neg⟩
    let step := headerStep out.heap (global_large I b) dim out.value valid
      (Nat.zero_lt_of_lt (Bridge.sourceIndex I).isLt) a.hdr.dimension a.hdr.stages shape.2.1
      (widened_large (global_large I b)) (parsed_capacity a n shape.2.1)
    let keys := (keysWork (parserWidth w) (labels (zeroRank I)) a.hdr.stages.val).value
    let p := a.cells.length
    Extension prep.heap out.heap ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) ∧
    RankRep out.heap labs (preparedView I c neg).labels.toList
      (queryRankSpace I b c (preparedView I c neg)) 4 ∧
    (∀ i : Bridge.Index I, (readRank out.heap labs dim i).value.val=zeroRank I i) ∧
    keys.length=p ∧ 22*p≤words.length ∧
    (∀ i : Cursor w, (step i).value=none ↔ p≤i.val) ∧
    ∃ last : Cursor w, ∃ cost,
      last.val=p ∧ Emits step a.hdr.stages.val (zeroWord (parserWidth w)) keys last cost ∧
      5*p≤cost ∧ prep.bitOperations+out.bitOperations+cost≤100000000000000000*(N I+1+w+words.length+1)^7 := by
  dsimp only
  obtain ⟨ext,addr,mem,rep,ranks⟩ :=
    actual_rank_retained I b fit (TenStore.componentAt id) (TenStore.signAt id)
  obtain ⟨cost,run,len,charge⟩ := actual_stream_spec I b fit id a shape
  have finish := query_uses_physical_words _ id words rest a parsed
  have transfers := emitted_word_transfers _ _ _ _ _ _ run (by
    intro k pkt next ok
    rw [header_step_exact] at ok ⊢
    exact next_key_packet_charge _ _ _ _ _ _ _ _ _ _ k pkt next ok)
  rw [len] at transfers
  refine ⟨ext,addr,mem,rep,ranks,len,finish,?_,_,cost,rfl,run,transfers,
    actual_stream_cost I b fit id a shape words rest parsed cost charge⟩
  intro i
  rw [header_step_exact]
  exact (next_key_stops _ _ _ _ _ _ _ _ _ _ i).trans
    (Iff.of_eq (congrArg (fun k : Nat => k≤i.val) (parsed_extent I _ id a shape).symm))

end Ohlc.StoredKeys







