import StoredPreparation.Record

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem rank_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (p : Word q)
    (xs : List Nat) (space : xs.length+2<2^q) (kind : Nat) (rep : RankRep H p xs space kind) :
    RankRep J p xs space kind :=
  ⟨Nat.lt_of_lt_of_le rep.live ext.next,(congrArg Fin.val (ext.frame p rep.live _)).trans rep.tag,
    (congrArg Fin.val (ext.frame p rep.live _)).trans rep.length,
    fun i=>(congrArg Fin.val (ext.frame p rep.live _)).trans (rep.contents i)⟩

theorem rank_list_labels (I : Instance) (b : Nat) :
    (rankListBits I b (buildCache I).value (Bridge.vertices I)).value=
      (ranksWork I (buildCache I).value (Bridge.vertices I)).value.toList := by
  have eq:=congrArg Vector.toList (packed_rank_list_value I b (buildCache I).value (Bridge.vertices I))
  simpa only [GraphBit.packRanks,Vector.toList,List.toArray_toList] using eq

theorem assemble_extension (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) :
    Extension H (assemble I b H header refs labels c pad neg room).heap :=
  store_extension H (record_space I b) (fieldsFrom (global_large I b) (getIndices H (global_large I b) header).value
    header refs labels c pad neg) room

theorem assemble_next (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) :
    (assemble I b H header refs labels c pad neg room).heap.next=H.next+1 :=
  store_next H (record_space I b) (fieldsFrom (global_large I b) (getIndices H (global_large I b) header).value
    header refs labels c pad neg) room

theorem assemble_words (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) :
    (assemble I b H header refs labels c pad neg room).heap.allocatedWords=H.allocatedWords+14 :=
  store_words H (record_space I b) (fieldsFrom (global_large I b) (getIndices H (global_large I b) header).value
    header refs labels c pad neg) room

theorem assemble_cost (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) :
    (assemble I b H header refs labels c pad neg room).bitOperations≤109*fee (globalWidth I b) := by
  have bound:=store_cost H (record_space I b) (fieldsFrom (global_large I b) (getIndices H (global_large I b) header).value
    header refs labels c pad neg) room
  change (getIndices H (global_large I b) header).bitOperations+_+32*fee (globalWidth I b)≤_
  rw [get_indices_cost];omega

theorem assemble_rep (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) (ready : HeaderReady I b H header)
    (matrices : PairRep H refs (global_dimension I b (Bridge.vertices I).length (canonical_size I))
      (prepareWork I (buildCache I).value c pad neg (Bridge.vertices I) rfl).value)
    (ranks : RankRep H labels (rankListBits I b (buildCache I).value (Bridge.vertices I)).value
      (Preparation1A.rank_space I b (buildCache I).value (Bridge.vertices I) rfl) 4)
    (start : (getIndices H (global_large I b) header).value.start.val=
      (lookupWork (Bridge.vertices I) sourceVertex (sourceMem I)).value.val)
    (finish : (finishIndex (getIndices H (global_large I b) header).value c.terminal).val=
      (lookupWork (Bridge.vertices I) (.terminal c.terminal) (terminalMem I c.terminal)).value.val) :
    RepresentsQuery I b c pad neg (assemble I b H header refs labels c pad neg room).heap
      (assemble I b H header refs labels c pad neg room).value (queryPreparation I (buildCache I).value c pad neg).value := by
  rw [←canonical_query I c pad neg]
  let p:=(getIndices H (global_large I b) header).value
  let f:=fieldsFrom (global_large I b) p header refs labels c pad neg
  have ext:=assemble_extension I b H header refs labels c pad neg room
  have headerRep:=header_specs I b H header ready
  have vertices:=vertices_rep_extension ext (global_large I b) p.vertices (Bridge.vertices I) headerRep.2.2
  have cache:=cache_rep_extension I ext (global_large I b) p.cache (buildCache I).value headerRep.2.1
  have mats:=Preparation1A.pack_matrix_pair H (assemble I b H header refs labels c pad neg room).heap ext refs
    (global_dimension I b (Bridge.vertices I).length (canonical_size I)) _ matrices
  have labs:=rank_rep_extension ext labels _ (Preparation1A.rank_space I b (buildCache I).value (Bridge.vertices I) rfl) 4 ranks
  have labsEq:=rank_list_labels I b
  have labrep : RankRep (assemble I b H header refs labels c pad neg room).heap labels
      (ranksWork I (buildCache I).value (Bridge.vertices I)).value.toList
      (queryRankSpace I b c (GraphBit.queryValue I (buildCache I).value c pad neg (Bridge.vertices I) rfl)) 4 := by
    simpa only [labsEq] using labs
  exact ⟨f,store_node H (record_space I b) f room,vertices,headerRep.1,mats,labrep,start,finish,
    header_extension I b ext header ready,cache,rfl,rfl,rfl⟩

end StoredPreparation
end Ohlc
