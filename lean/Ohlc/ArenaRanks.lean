import Ohlc.ArenaPackets

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

theorem rank_fields_fit (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) :
    ∀x∈(rankListBits I b C vs).value,x<2^(globalWidth I b) := by
  intro x mem
  rw [rank_list_value] at mem
  obtain ⟨v,hv,rfl⟩:=List.mem_map.mp mem
  have bound := rank_value_bound I C v ⟨2^b,bounds v hv⟩
  have cap:=global_cubic_capacity I b
  have grow : N I+1≤(N I+1)^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤3 by decide)
  omega

theorem rank_space (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex)
    (size : vs.length≤32*(N I+1)^2) :
    (rankListBits I b C vs).value.length+2<2^(globalWidth I b) := by
  rw [rank_list_length]
  have dim := global_dimension I b vs.length size
  dsimp only [Dimension] at dim
  omega

/-- Compute the rank list once, reuse it as the packer's input, and charge its
    serialization and vector allocation. This does not embed the vertex cache. -/
def frontendRanks (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) (size : vs.length≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (room : H.next+2<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let labels := rankListBits I b C vs
  let packed := Storage.packRanks H (by have h:=global_large I b; omega) labels.value
    (rank_fields_fit I b fit C vs bounds) (rank_space I b C vs size) room
  ⟨packed.value,packed.heap,labels.bitOperations+packed.bitOperations+4*fee (globalWidth I b)⟩

theorem frontend_ranks_rep (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) (size : vs.length≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (room : H.next+2<2^(globalWidth I b)) :
    RankRep (frontendRanks I b fit C vs bounds size H room).heap (frontendRanks I b fit C vs bounds size H room).value
      (rankListBits I b C vs).value (rank_space I b C vs size) 4 := by
  dsimp only [frontendRanks]
  exact pack_ranks_rep _ _ _ _ _ _

theorem frontend_ranks_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) (size : vs.length≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (room : H.next+2<2^(globalWidth I b)) :
    packedRankValue (frontendRanks I b fit C vs bounds size H room).heap (frontendRanks I b fit C vs bounds size H room).value
      (rankListBits I b C vs).value.length (rank_space I b C vs size)=
      Vector.cast (rank_list_length I b C vs).symm
        (GraphBit.packRanks vs
          (rankListBits I b C vs).value
          (rank_list_length I b C vs)) :=
  packed_ranks_value _ _ _ _ _ _ (frontend_ranks_rep I b fit C vs bounds size H room)

theorem frontend_ranks_words (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) (size : vs.length≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (room : H.next+2<2^(globalWidth I b)) :
    (frontendRanks I b fit C vs bounds size H room).heap.allocatedWords=H.allocatedWords+2*vs.length+4 := by
  dsimp only [frontendRanks]
  rw [pack_ranks_words,rank_list_length]

theorem frontend_ranks_cost (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (vs : List Vertex)
    (bounds : ∀v∈vs,VertexBound (N I) (2^b) v) (size : vs.length≤32*(N I+1)^2)
    (H : Heap (globalWidth I b)) (room : H.next+2<2^(globalWidth I b)) :
    (frontendRanks I b fit C vs bounds size H room).bitOperations≤
      401000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  have labels := Nat.le_trans (rank_list_bound I b C vs bounds)
    (quadratic_scan_scale I b fit vs.length 2000 size)
  have labelSize : (rankListBits I b C vs).value.length≤32*(N I+1)^2 := by
    rw [rank_list_length]; exact size
  have packed := rank_packing_polynomial I b H (by have h:=global_large I b; omega)
    _ (rank_fields_fit I b fit C vs bounds) (rank_space I b C vs size) room labelSize
  have grow : (N I+1)^2≤(N I+1)^4 := Nat.pow_le_pow_right (by omega) (by decide : 2≤4)
  have one : 1≤(N I+1)^4 := Nat.one_le_pow _ _ (by omega)
  have scale := Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 26400000 grow)
  have feeBound:=global_fee_linear I b
  have fixed := Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 64000000 one)
  dsimp only [frontendRanks]
  simp only [Nat.mul_assoc] at labels packed scale fixed ⊢
  omega

end Arena
end Ohlc
