import StoredPreparation.RankSource

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem rank_header_space (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header) :
    (getIndices H (global_large I b) header).value.count.val+2<2^(globalWidth I b) := by
  rw [(header_specs I b H header ready).1]
  have dim:=global_dimension I b (Bridge.vertices I).length (canonical_size I)
  dsimp only [Dimension] at dim
  omega

theorem rank_context_count (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header) :
    (readContext H (global_large I b) (getIndices H (global_large I b) header).value.cache).value.parameters.count=N I :=
  congrArg ParameterData.count (read_context_rep I H (global_large I b)
    (getIndices H (global_large I b) header).value.cache (buildCache I).value (header_specs I b H header ready).2.1).1

def sourceRanks (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let p:=getIndices H (global_large I b) header
  let ctx:=readContext H (global_large I b) p.value.cache
  let valid : RankInput I b H p.value.vertices ctx.value.parameters.count p.value.count.val:=
    ⟨(header_specs I b H header ready).2.2,rank_context_count I b H header ready,(header_specs I b H header ready).1⟩
  let data:=allocate H ⟨3,by have h:=global_large I b;omega⟩ p.value.count.val
    (rank_header_space I b H header ready) room (rankPayload I b fit H p.value.vertices ctx.value.parameters.count p.value.count.val valid)
  ⟨data.value,data.heap,p.bitOperations+ctx.bitOperations+data.bitOperations+32*fee (globalWidth I b)⟩

theorem source_ranks_next (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    (sourceRanks I b fit H header ready room).heap.next=H.next+1 := by
  dsimp only [sourceRanks]
  rw [allocate_next]

theorem source_ranks_words (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    (sourceRanks I b fit H header ready room).heap.allocatedWords=H.allocatedWords+(Bridge.vertices I).length+2 := by
  dsimp only [sourceRanks]
  rw [allocate_words,(header_specs I b H header ready).1]

theorem source_ranks_extension (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    Extension H (sourceRanks I b fit H header ready room).heap := by
  dsimp only [sourceRanks]
  exact allocate_extension H _ _ _ room _

theorem allocate_rank_rep {q : Nat} (H : Heap q) (large : 4<2^q) (n : Nat)
    (space : n+2<2^q) (room : H.next+1<2^q) (payload : Fin n→BitWork (Word q))
    (xs : List Nat) (len : xs.length=n) (values : ∀i : Fin n,(payload i).value.val=xs[i.val]'(by rw [len];exact i.isLt)) :
    RankRep (allocate H ⟨3,by omega⟩ n space room payload).heap
      (allocate H ⟨3,by omega⟩ n space room payload).value xs (by rw [len];exact space) 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next];omega
  · rw [allocate_tag]
  · rw [allocate_length,len]
  · intro i
    have hi : i.val<n:=by rw [←len];exact i.isLt
    rw [allocate_payload H (⟨3,by omega⟩ : Word q) n space room payload ⟨i.val,hi⟩]
    exact values ⟨i.val,hi⟩

attribute [local irreducible] rankPayload vertexAt rankScalar getIndices readContext


theorem source_ranks_rep (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    RankRep (sourceRanks I b fit H header ready room).heap (sourceRanks I b fit H header ready room).value
      ((Bridge.vertices I).map (rankValue I (buildCache I).value))
      (by simp only [List.length_map];have d:=global_dimension I b (Bridge.vertices I).length (canonical_size I);dsimp [Dimension] at d;omega) 3 := by
  let p:=getIndices H (global_large I b) header
  let ctx:=readContext H (global_large I b) p.value.cache
  let valid : RankInput I b H p.value.vertices ctx.value.parameters.count p.value.count.val:=
    ⟨(header_specs I b H header ready).2.2,rank_context_count I b H header ready,(header_specs I b H header ready).1⟩
  let payload:=rankPayload I b fit H p.value.vertices ctx.value.parameters.count p.value.count.val valid
  have count : p.value.count.val=(Bridge.vertices I).length:=(header_specs I b H header ready).1
  have result:=allocate_rank_rep H (Preparation1A.large4 I b) p.value.count.val
    (rank_header_space I b H header ready) room payload
    ((Bridge.vertices I).map (rankValue I (buildCache I).value))
    (by rw [List.length_map,count]) (by
      intro i
      rw [rank_payload_value]
      simp only [List.getElem_map])
  exact result

theorem source_ranks_exact (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+1<2^(globalWidth I b)) :
    RankRep (sourceRanks I b fit H header ready room).heap (sourceRanks I b fit H header ready room).value
      (rankListBits I b (buildCache I).value (Bridge.vertices I)).value
      (Preparation1A.rank_space I b (buildCache I).value (Bridge.vertices I) rfl) 3 := by
  simpa only [rank_list_value] using source_ranks_rep I b fit H header ready room

end StoredPreparation
end Ohlc
