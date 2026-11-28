import Ohlc.VertexRawRoot

set_option autoImplicit false
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

/-- Actual checker boundary: reads the stored Cache header, its parameter
    record, and one stored vertex node before testing its fields. -/
def checkStored {q : Nat} (H : Heap q) (large : 12<2^q) (cache vertex : Word q) : BitWork Bool :=
  let context:=readContext H large cache
  let read:=getVertex H large vertex
  let checked:=storedValid H large context.value read.value.1
  ⟨checked.value,context.bitOperations+read.bitOperations+checked.bitOperations+16*fee q⟩

theorem checked_stored_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache ptr : Word q)
    (C : Cache I) (cache_rep : CacheRep I H large cache C) (v : Vertex) (vs : List Vertex)
    (rep : VerticesRep H large ptr (v::vs)) :
    (checkStored H large cache ptr).value=true ↔ vertexValid I v := by
  have h:=vertices_head H large ptr v vs rep
  dsimp only [checkStored]
  rw [h.1]
  exact stored_valid_value I H large _ (read_context_rep I H large cache C cache_rep) v

theorem checked_stored_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache ptr : Word (globalWidth I b)) (C : Cache I) (cache_rep : CacheRep I H (global_large I b) cache C)
    (v : Vertex) (vs : List Vertex) (rep : VerticesRep H (global_large I b) ptr (v::vs))
    (fields : VertexFields I v) :
    (checkStored H (global_large I b) cache ptr).bitOperations≤800*(N I+1)*fee (globalWidth I b) := by
  have h:=vertices_head H (global_large I b) ptr v vs rep
  have valid:=stored_valid_cost I b fit H (readContext H (global_large I b) cache).value
    (read_context_rep I H (global_large I b) cache C cache_rep) v fields
  dsimp only [checkStored]
  rw [read_context_cost,get_vertex_cost,h.1]
  simp only [Nat.add_mul,Nat.mul_assoc] at valid ⊢; omega

theorem checked_stored_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache ptr : Word (globalWidth I b)) (C : Cache I) (cache_rep : CacheRep I H (global_large I b) cache C)
    (v : Vertex) (vs : List Vertex) (rep : VerticesRep H (global_large I b) ptr (v::vs))
    (fields : VertexFields I v) :
    (checkStored H (global_large I b) cache ptr).bitOperations≤12800000000*(N I+1)*(combinedWidth I b)^2 := by
  have base:=checked_stored_cost I b fit H cache ptr C cache_rep v vs rep fields
  have fee:=Nat.mul_le_mul_left (800*(N I+1)) (global_fee_linear I b)
  calc
    _≤800*(N I+1)*Storage.fee (globalWidth I b) := base
    _≤(800*(N I+1))*(16000000*(combinedWidth I b)^2) := fee
    _=(800*16000000)*(N I+1)*(combinedWidth I b)^2 := by ac_rfl
    _=12800000000*(N I+1)*(combinedWidth I b)^2 := rfl

theorem raw_value_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    VerticesRep (generateRaw I b fit).result.heap (global_large I b) (generateRaw I b fit).result.value.vertices
      (Weighted.vertexCandidates I) ∧
    (inspectVertices (generateRaw I b fit).result.heap (global_large I b) (generateRaw I b fit).result.value.count
      (generateRaw I b fit).result.value.vertices).value=(PrepareBit.verticesBits I (buildCache I).value).value ∧
    CacheRep I (generateRaw I b fit).result.heap (global_large I b) (generateRaw I b fit).result.value.cache (buildCache I).value ∧
    Extension (constructCache I b fit).heap (generateRaw I b fit).result.heap ∧
    (generateRaw I b fit).result.heap.next≤84*(N I+1)^2 ∧
    (generateRaw I b fit).result.heap.next<2^(globalWidth I b) ∧
    (generateRaw I b fit).result.heap.allocatedWords≤600*(N I+1)^2 ∧
    (generateRaw I b fit).result.bitOperations≤120000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have cap:=vertex_arena_capacity I b
  have bound:=(generateRaw I b fit).next_le
  exact ⟨(generateRaw I b fit).represented,raw_candidates_exact I b fit,(generateRaw I b fit).cache_rep,
    (generateRaw I b fit).extended,bound,by omega,(generateRaw I b fit).words_le,(generateRaw I b fit).charge⟩

/-- Partial result: complete raw generation and per-node validity, not a
    complete stored filtering loop or a filtered-output cost theorem. -/
theorem stored_checker_root (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache ptr : Word (globalWidth I b)) (C : Cache I) (cache_rep : CacheRep I H (global_large I b) cache C)
    (v : Vertex) (vs : List Vertex) (rep : VerticesRep H (global_large I b) ptr (v::vs))
    (fields : VertexFields I v) :
    ((checkStored H (global_large I b) cache ptr).value=true ↔ vertexValid I v) ∧
    (checkStored H (global_large I b) cache ptr).bitOperations≤12800000000*(N I+1)*(combinedWidth I b)^2 :=
  ⟨checked_stored_value I H (global_large I b) cache ptr C cache_rep v vs rep,
    checked_stored_bit_bound I b fit H cache ptr C cache_rep v vs rep fields⟩

end VertexArena
end Ohlc
