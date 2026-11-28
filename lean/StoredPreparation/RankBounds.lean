import StoredPreparation.Ranks

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem source_ranks_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    (sourceRanks I b fit H header ready room).bitOperations≤500000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let p:=getIndices H (global_large I b) header
  let ctx:=readContext H (global_large I b) p.value.cache
  let valid : RankInput I b H p.value.vertices ctx.value.parameters.count p.value.count.val:=
    ⟨(header_specs I b H header ready).2.2,rank_context_count I b H header ready,(header_specs I b H header ready).1⟩
  let payload:=rankPayload I b fit H p.value.vertices ctx.value.parameters.count p.value.count.val valid
  have size : p.value.count.val≤32*(N I+1)^2:=by rw [(header_specs I b H header ready).1];exact canonical_size I
  have one2 : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have one4 : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have factor : 23*p.value.count.val+43≤779*(N I+1)^2:=by omega
  have callback : ∀i,(payload i).bitOperations≤(779*(N I+1)^2)*fee (globalWidth I b):=fun i=>
    Nat.le_trans (rank_payload_cost I b fit H p.value.vertices ctx.value.parameters.count p.value.count.val valid i)
      (Nat.mul_le_mul_right (fee (globalWidth I b)) factor)
  have raw:=allocate_cost H (⟨3,by have h:=global_large I b;omega⟩ : Word (globalWidth I b))
    p.value.count.val (rank_header_space I b H header ready) room payload ((779*(N I+1)^2)*fee (globalWidth I b)) callback
  have field : (779*(N I+1)^2)*fee (globalWidth I b)+2*fee (globalWidth I b)≤(781*(N I+1)^2)*fee (globalWidth I b) := by
    have factor : 779*(N I+1)^2+2≤781*(N I+1)^2:=by omega
    simpa only [Nat.add_mul] using Nat.mul_le_mul_right (fee (globalWidth I b)) factor
  have product:=Nat.mul_le_mul size field
  have eq : (32*(N I+1)^2)*((781*(N I+1)^2)*fee (globalWidth I b))=24992*(N I+1)^4*fee (globalWidth I b):=by
    rw [←Nat.mul_assoc]
    have h:=(monomial_product 2 2 32 781 (N I+1))
    simpa only [Nat.reduceMul,Nat.reduceAdd] using congrArg (fun x=>x*fee (globalWidth I b)) h
  rw [eq] at product
  have fixed:=Nat.mul_le_mul_right (fee (globalWidth I b)) (Nat.mul_le_mul_left 113 one4)
  have total : (sourceRanks I b fit H header ready room).bitOperations≤25105*(N I+1)^4*fee (globalWidth I b) := by
    change (getIndices H (global_large I b) header).bitOperations+
      (readContext H (global_large I b) p.value.cache).bitOperations+
      (allocate H (⟨3,by have h:=global_large I b;omega⟩ : Word (globalWidth I b)) p.value.count.val
        (rank_header_space I b H header ready) room payload).bitOperations+32*fee (globalWidth I b)≤_
    rw [get_indices_cost,read_context_cost]
    simp only [Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at raw product fixed ⊢
    omega
  have scaled:=Nat.mul_le_mul_left (25105*(N I+1)^4) (global_fee_linear I b)
  have normal : (25105*(N I+1)^4)*(16000000*(combinedWidth I b)^2)=401680000000*(N I+1)^4*(combinedWidth I b)^2:=by
    calc
      _=(25105*16000000)*(N I+1)^4*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [normal] at scaled
  simp only [Nat.mul_assoc] at total scaled ⊢
  omega

/-- Gate 3 packer. Native rankListBits/storeRanks are never executed. The
    generated source is stored, and the existing stored packer reads it. -/
def ranks (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let p:=getIndices H (global_large I b) header
  let source:=sourceRanks I b fit H header ready (by omega)
  let packed:=packStoredRanks source.heap (Preparation1A.large4 I b) source.value p.value.count.val
    (rank_header_space I b H header ready) (by rw [source_ranks_next];omega)
  ⟨packed.value,packed.heap,p.bitOperations+source.bitOperations+packed.bitOperations+32*fee (globalWidth I b)⟩

theorem ranks_next (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    (ranks I b fit H header ready room).heap.next=H.next+2 := by
  dsimp only [ranks,packStoredRanks]
  rw [allocate_next,source_ranks_next]

theorem ranks_words (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    (ranks I b fit H header ready room).heap.allocatedWords=H.allocatedWords+2*(Bridge.vertices I).length+4 := by
  dsimp only [ranks,packStoredRanks]
  rw [allocate_words,source_ranks_words,(header_specs I b H header ready).1]
  omega

theorem ranks_extension (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    Extension H (ranks I b fit H header ready room).heap := by
  let source:=sourceRanks I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have first:=source_ranks_extension I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have last : Extension source.heap (packStoredRanks source.heap (Preparation1A.large4 I b) source.value
      (getIndices H (global_large I b) header).value.count.val (rank_header_space I b H header ready)
      (by dsimp only [source];rw [source_ranks_next];omega)).heap :=
    allocate_extension source.heap _ _ _ (by dsimp only [source];rw [source_ranks_next];omega) _
  exact extension_trans first last

theorem pack_same_length {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (n : Nat)
    (xs : List Nat) (eq : n=xs.length) (space : n+2<2^q) (room : H.next+1<2^q)
    (rep : RankRep H p xs (by rw [←eq];exact space) 3) :
    RankRep (packStoredRanks H large p n space room).heap (packStoredRanks H large p n space room).value
      xs (by rw [←eq];exact space) 4 := by
  subst n
  exact pack_stored_ranks_rep H large p xs space room rep

attribute [local irreducible] sourceRanks

theorem ranks_rep (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    RankRep (ranks I b fit H header ready room).heap (ranks I b fit H header ready room).value
      (rankListBits I b (buildCache I).value (Bridge.vertices I)).value
      (Preparation1A.rank_space I b (buildCache I).value (Bridge.vertices I) rfl) 4 := by
  let source:=sourceRanks I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have rep:=source_ranks_exact I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have eq : (getIndices H (global_large I b) header).value.count.val=
      (rankListBits I b (buildCache I).value (Bridge.vertices I)).value.length:=by
    rw [rank_list_length];exact (header_specs I b H header ready).1
  have output:=pack_same_length source.heap (Preparation1A.large4 I b) source.value
    (getIndices H (global_large I b) header).value.count.val
    (rankListBits I b (buildCache I).value (Bridge.vertices I)).value eq
    (rank_header_space I b H header ready) (by dsimp only [source];rw [source_ranks_next];omega) rep
  rw [ranks.eq_def]
  dsimp only
  exact output

theorem ranks_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    (ranks I b fit H header ready room).bitOperations≤600000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let source:=sourceRanks I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have first:=source_ranks_cost I b fit H header ready (show H.next+1<2^(globalWidth I b) by omega)
  have packed:=pack_stored_ranks_cost source.heap (Preparation1A.large4 I b) source.value
    (getIndices H (global_large I b) header).value.count.val (rank_header_space I b H header ready)
    (by dsimp only [source];rw [source_ranks_next];omega)
  have count : (getIndices H (global_large I b) header).value.count.val≤32*(N I+1)^2:=by
    rw [(header_specs I b H header ready).1];exact canonical_size I
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have factor : 3*(getIndices H (global_large I b) header).value.count.val+61≤157*(N I+1)^2:=by omega
  have scaled:=Nat.mul_le_mul factor (global_fee_linear I b)
  have normal : (157*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=2512000000*(N I+1)^2*(combinedWidth I b)^2:=by
    calc
      _=(157*16000000)*(N I+1)^2*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [normal] at scaled
  have rise:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (raise_degree (show 0<N I+1 by omega) 2512000000 2 4 (by decide))
  have tail : (packStoredRanks source.heap (Preparation1A.large4 I b) source.value
      (getIndices H (global_large I b) header).value.count.val (rank_header_space I b H header ready)
      (by dsimp only [source];rw [source_ranks_next];omega)).bitOperations+56*fee (globalWidth I b)≤
      (3*(getIndices H (global_large I b) header).value.count.val+61)*fee (globalWidth I b):=by
    simp only [Nat.add_mul] at packed ⊢;omega
  have bound:=Nat.le_trans tail scaled
  rw [ranks.eq_def]
  dsimp only
  rw [get_indices_cost]
  change 24*fee (globalWidth I b)+source.bitOperations+_+32*fee (globalWidth I b)≤_
  change source.bitOperations≤_ at first
  dsimp only [source] at first bound ⊢
  simp only [Nat.mul_assoc] at first bound rise ⊢
  omega

/-- Gate 3: stored source generation, exact native-spec order and stored pack.
    Native lists occur only in this representation statement, never at runtime. -/
theorem stored_ranks_root (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    RankRep (ranks I b fit H header ready room).heap (ranks I b fit H header ready room).value
      (rankListBits I b (buildCache I).value (Bridge.vertices I)).value
      (Preparation1A.rank_space I b (buildCache I).value (Bridge.vertices I) rfl) 4 ∧
    Extension H (ranks I b fit H header ready room).heap ∧
    (ranks I b fit H header ready room).heap.next=H.next+2 ∧
    (ranks I b fit H header ready room).heap.allocatedWords=H.allocatedWords+2*(Bridge.vertices I).length+4 ∧
    (ranks I b fit H header ready room).bitOperations≤600000000000*(N I+1)^4*(combinedWidth I b)^2 :=
  ⟨ranks_rep I b fit H header ready room,ranks_extension I b fit H header ready room,
    ranks_next I b fit H header ready room,ranks_words I b fit H header ready room,
    ranks_cost I b fit H header ready room⟩

end StoredPreparation
end Ohlc
