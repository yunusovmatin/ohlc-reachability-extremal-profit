import StoredKeys.Boundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore StoredPreparation
attribute [local irreducible] Bridge.vertices actualOrder StoredPreparation.prepare

theorem actual_rank_retained (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep := StoredPreparation.prepare I b fit c true neg
    let out := actualOrder I b fit c neg
    let n := (Bridge.vertices I).length
    let labs := (loadPrepared prep.heap prep.value (record_space I b)).value.labels
    Extension prep.heap out.heap ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤171000*(N I+1)^5+4*(n+n^2) ∧
    RankRep out.heap labs (preparedView I c neg).labels.toList
      (queryRankSpace I b c (preparedView I c neg)) 4 ∧
    (∀ i : Bridge.Index I,
      (readRank out.heap labs (global_dimension I b n (CanonicalArena.canonical_size I)) i).value.val=zeroRank I i) := by
  dsimp only
  let prep := StoredPreparation.prepare I b fit c true neg
  let out := actualOrder I b fit c neg
  let labs := (loadPrepared prep.heap prep.value (record_space I b)).value.labels
  let dim := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
  have h := (actual_order_root I b fit c neg).2
  have room := actual_order_room I b fit c neg
  have words := StoredPreparation.prepare_words I b fit c true neg
  have ranks := (actual_rank_read I b fit c neg).1
  refine ⟨h.1,?_,Nat.le_trans h.2.2.1 (Nat.add_le_add_right words _),
    rank_rep_extension h.1 labs _ _ 4 ranks,?_⟩
  · exact Nat.lt_of_le_of_lt h.2.1 room
  · intro i
    have same := (actual_rank_read I b fit c neg).2 i
    have live := ranks.live
    change (out.heap.memory labs (payloadOffset dim i)).val=_
    rw [h.1.frame labs live]
    exact same

theorem actual_stream_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (words rest : List (Word (globalWidth I b+1)))
    (parsed : takePackedQuery (widened_large (global_large I b)) id words=some (a,rest))
    (cost : Nat)
    (walk : cost≤a.cells.length*(14*(Bridge.vertices I).length*fee (globalWidth I b)+
      96*fee (parserWidth (globalWidth I b+1)))+32*fee (parserWidth (globalWidth I b+1))) :
    let c := TenStore.componentAt id
    let neg := TenStore.signAt id
    let prep := StoredPreparation.prepare I b fit c true neg
    let order := actualOrder I b fit c neg
    prep.bitOperations+order.bitOperations+cost≤
      100000000000000000*(N I+1+(globalWidth I b+1)+words.length+1)^7 := by
  dsimp only
  let w := globalWidth I b+1
  let p := a.cells.length
  let n := (Bridge.vertices I).length
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := StoredPreparation.prepare I b fit c true neg
  let out := actualOrder I b fit c neg
  let s := N I+1+w+words.length+1
  let L := combinedWidth I b
  let F := fee (parserWidth w)
  have np : n≤p := (shaped_stages_bound I (parsed_extent I _ id a shape)).2
  have pm : p≤words.length := by
    have physical := query_uses_physical_words _ id words rest a parsed
    change 22*p≤words.length at physical
    omega
  have setup := StoredPreparation.prepare_cost I b fit c true neg
  have sorted := (actual_order_root I b fit c neg).2.2.2.2
  have fw : fee (globalWidth I b)≤F := actual_width_mono I b
  have order := Nat.le_trans sorted (Nat.mul_le_mul_left (400*(n+1)^2) fw)
  have joined := Nat.add_le_add setup order
  have ready : prep.bitOperations+out.bitOperations≤60000000000000000*(N I+1)^5*L^2+
      (400*(n+1)^2+16)*F :=
    Nat.le_trans joined (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
  have each := Nat.mul_le_mul (Nat.mul_le_mul_left 14 np) fw
  have tail : cost≤(p*(14*p+96)+32)*F := by
    have up := Nat.add_le_add_right (Nat.mul_le_mul_left p (Nat.add_le_add_right each (96*F))) (32*F)
    exact Nat.le_trans walk (by simpa only [Nat.add_mul,Nat.mul_assoc] using up)
  exact polynomial_charge (N I+1) L w n p words.length s _ cost
    (by dsimp only [s]; omega) (by dsimp only [s]; omega)
    (Nat.le_trans (original_word_covers_front I b) (by dsimp only [s]; omega))
    (by dsimp only [s]; omega) np pm (by dsimp only [s]; omega) ready tail

end Ohlc.StoredKeys

