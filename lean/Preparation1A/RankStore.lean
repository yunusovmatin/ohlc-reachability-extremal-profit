import Preparation1A.Readout

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Ohlc
namespace Preparation1A
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem vertices_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : ∀v∈vs,VertexBound (N I) (2^b) v := by
  have eq : vs=(indexedVertices I b C).value:=agree.trans (indexed_vertices_agree I b C).symm
  rw [eq]; exact indexed_vertex_bound I b fit C

theorem rank_values_fit (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    ∀x∈(rankListBits I b C vs).value,x<2^(globalWidth I b) := by
  intro x hx
  rw [rank_list_value] at hx
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hx
  have bound:=rank_value_bound I C v ⟨_,vertices_bound I b fit C vs agree v hv⟩
  have w:=GraphBit.rank_width I b _ bound
  have room : wordBudget I b≤globalWidth I b:=by
    dsimp only [wordBudget,globalWidth,combinedWidth]; omega
  exact nat_magnitude_of_width _ _ (Nat.le_trans w room)

theorem rank_space (I : Instance) (b : Nat) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (rankListBits I b C vs).value.length+2<2^(globalWidth I b) := by
  have dim:=global_dimension I b vs.length (Loop.supplied_vertices_size I vs agree)
  rw [rank_list_length]
  dsimp only [Dimension] at dim
  omega

theorem loop_rank_room (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (Loop.execute I b fit C c pad neg vs agree).1.heap.next+2<2^(globalWidth I b) := by
  have cursor:=Loop.execute_next I b fit C c pad neg vs agree
  have count:=actual_candidate_count I C c
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

theorem pack_extension {q : Nat} (H : Heap q) (large : 4<2^q)
    (xs : List Nat) (fit : ∀x∈xs,x<2^q) (space : xs.length+2<2^q) (room : H.next+2<2^q) :
    Extension H (Storage.packRanks H large xs fit space room).heap := by
  dsimp only [Storage.packRanks,storeRanks,packStoredRanks]
  exact extension_trans (allocate_extension _ _ _ _ _ _) (allocate_extension _ _ _ _ _ _)

theorem pack_next {q : Nat} (H : Heap q) (large : 4<2^q)
    (xs : List Nat) (fit : ∀x∈xs,x<2^q) (space : xs.length+2<2^q) (room : H.next+2<2^q) :
    (Storage.packRanks H large xs fit space room).heap.next=H.next+2 := by
  dsimp only [Storage.packRanks,storeRanks,packStoredRanks]
  rw [allocate_next,allocate_next]

theorem large4 (I : Instance) (b : Nat) : 4<2^(globalWidth I b):=
  Nat.lt_trans (by decide : 4<12) (global_large I b)

def ranks (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let list:=rankListBits I b C vs
  let stored:=Storage.packRanks H (large4 I b) list.value
    (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room
  ⟨stored.value,stored.heap,list.bitOperations+stored.bitOperations+8*fee (globalWidth I b)⟩

theorem ranks_rep (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) :
    RankRep (ranks I b fit C vs agree H room).heap (ranks I b fit C vs agree H room).value
      (rankListBits I b C vs).value (rank_space I b C vs agree) 4 := by
  exact pack_ranks_rep H (large4 I b) _ (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room

theorem ranks_extension (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) : Extension H (ranks I b fit C vs agree H room).heap :=
  pack_extension H (large4 I b) _ (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room

theorem ranks_next (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) : (ranks I b fit C vs agree H room).heap.next=H.next+2 :=
  pack_next H (large4 I b) _ (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room

theorem ranks_words (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) :
    (ranks I b fit C vs agree H room).heap.allocatedWords=H.allocatedWords+2*vs.length+4 := by
  simpa only [ranks,rank_list_length] using
    pack_ranks_words H (large4 I b) (rankListBits I b C vs).value
      (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room

theorem ranks_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b))
    (room : H.next+2<2^(globalWidth I b)) :
    (ranks I b fit C vs agree H room).bitOperations≤500000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  have eq : vs=(indexedVertices I b C).value:=agree.trans (indexed_vertices_agree I b C).symm
  have listBound : (rankListBits I b C vs).bitOperations≤26400000*(N I+1)^2*(combinedWidth I b)^2:=by
    rw [eq]; exact indexed_rank_list_polynomial I b fit C
  have packed:=rank_packing_polynomial I b H (large4 I b) (rankListBits I b C vs).value
    (rank_values_fit I b fit C vs agree) (rank_space I b C vs agree) room
    (show (rankListBits I b C vs).value.length≤32*(N I+1)^2 by
      rw [rank_list_length]; exact Loop.supplied_vertices_size I vs agree)
  have raised:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 26400000 2 4 (by decide))
  have feeBound:=global_fee_linear I b
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have feeLift:=Nat.mul_le_mul_right (128000000*(combinedWidth I b)^2) one
  change (rankListBits I b C vs).bitOperations+(Storage.packRanks H _ _ _ _ room).bitOperations+
    8*fee (globalWidth I b)≤_
  simp only [Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^4) 128000000] at *
  omega

end Preparation1A
end Ohlc
