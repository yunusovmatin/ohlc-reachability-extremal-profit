import StoredPreparation.ExecuteBounds

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def vertexAt {q : Nat} (H : Heap q) (large : 12<2^q) (root : Word q) (i : Nat) : BitWork Vertex :=
  let cursor:=suffixPointer H large i root
  let node:=getVertex H large cursor.value
  ⟨node.value.1,cursor.bitOperations+node.bitOperations+4*fee q⟩

theorem vertex_at_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (root : Word q) (rep : VerticesRep H large root xs) (i : Nat) (hi : i<xs.length) :
    (vertexAt H large root i).value=xs[i] := by
  induction xs generalizing root i with
  | nil=>simp at hi
  | cons x xs ih=>
    have head:=vertices_head H large root x xs rep
    cases i with
    | zero=>exact head.1
    | succ i=>
      change (vertexAt H large (getVertex H large root).value.2 i).value=xs[i]'(by simp only [List.length_cons] at hi;omega)
      exact ih _ head.2 i (by simp only [List.length_cons] at hi;omega)

theorem vertex_at_cost {q : Nat} (H : Heap q) (large : 12<2^q) (root : Word q) (i : Nat) :
    (vertexAt H large root i).bitOperations=(23*i+25)*fee q := by
  dsimp only [vertexAt]
  rw [suffix_pointer_cost,get_vertex_cost]
  simp only [Nat.add_mul];omega

def rankScalar (q size : Nat) (v : Vertex) : BitWork Nat :=
  let index:=match v with | .boundary i _ | .postLoss i _=>i | .terminal _=>size
  let twice:=indexAddBits index index
  let result:=match v with
    | .boundary _ _=>twice
    | _=>let next:=indexAddBits twice.value 1
         ⟨next.value,twice.bitOperations+next.bitOperations⟩
  ⟨result.value,result.bitOperations+12*fee q⟩

theorem rank_scalar_value (I : Instance) (q : Nat) (size : Nat) (eq : size=N I) (v : Vertex) :
    (rankScalar q size v).value=rankValue I (buildCache I).value v := by
  cases v <;> simp only [rankScalar,indexAddBits,rankValue,(buildCache I).value.size_eq,eq] <;> omega

theorem double_count_capacity (I : Instance) (b : Nat) : 2*N I+2<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have grow : N I+1≤(N I+1)^3:=by
    simpa only [Nat.pow_one] using (Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤3 by decide))
  omega

theorem rank_scalar_cost (I : Instance) (b size : Nat) (eq : size=N I) (v : Vertex)
    (bound : VertexBound (N I) (2^b) v) :
    (rankScalar (globalWidth I b) size v).bitOperations≤14*fee (globalWidth I b) := by
  have cap:=double_count_capacity I b
  have large:=global_large I b
  cases v with
  | boundary i l=>
    have less:=bound.1
    have add:=nat_school_fee large i i (by omega) (by omega)
    dsimp only [rankScalar,indexAddBits];omega
  | postLoss i z=>
    change i≤N I at bound
    have add:=nat_school_fee large i i (by omega) (by omega)
    have next:=nat_school_fee large (i+i) 1 (by omega) (by omega)
    dsimp only [rankScalar,indexAddBits];omega
  | terminal t=>
    have add:=nat_school_fee large size size (by omega) (by omega)
    have next:=nat_school_fee large (size+size) 1 (by omega) (by omega)
    dsimp only [rankScalar,indexAddBits];omega

def RankInput (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (root : Word (globalWidth I b)) (size n : Nat) : Prop :=
  VerticesRep H (global_large I b) root (Bridge.vertices I) ∧ size=N I ∧ n=(Bridge.vertices I).length

def boundedLabel {q : Nat} (label : BitWork Nat) (fits : label.value<2^q) (readCost : Nat) : BitWork (Word q) :=
  ⟨⟨label.value,fits⟩,readCost+label.bitOperations+4*fee q⟩

theorem bounded_label_value {q : Nat} (label : BitWork Nat) (fits : label.value<2^q) (readCost : Nat) :
    (boundedLabel label fits readCost).value.val=label.value := rfl

def rankPayload (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (root : Word (globalWidth I b)) (size n : Nat) (valid : RankInput I b H root size n) (i : Fin n) :
    BitWork (Word (globalWidth I b)) :=
  let v:=vertexAt H (global_large I b) root i.val
  let label:=rankScalar (globalWidth I b) size v.value
  let fits : label.value<2^(globalWidth I b):=by
    have hi : i.val<(Bridge.vertices I).length:=by rw [←valid.2.2];exact i.isLt
    have ve:=vertex_at_value H (global_large I b) (Bridge.vertices I) root valid.1 i.val hi
    have eq:=rank_scalar_value I (globalWidth I b) size valid.2.1 v.value
    have vb:=(Preparation1A.vertices_bound I b fit (buildCache I).value (Bridge.vertices I) rfl)
      _ (List.getElem_mem hi)
    have small:=rank_value_bound I (buildCache I).value (Bridge.vertices I)[i.val] ⟨2^b,vb⟩
    rw [eq,ve]
    have cap:=double_count_capacity I b
    omega
  boundedLabel label fits v.bitOperations

theorem rank_payload_value (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (root : Word (globalWidth I b)) (size n : Nat) (valid : RankInput I b H root size n) (i : Fin n) :
    (rankPayload I b fit H root size n valid i).value.val=
      rankValue I (buildCache I).value ((Bridge.vertices I)[i.val]'(by rw [←valid.2.2];exact i.isLt)) := by
  have first:=congrArg (fun r=>r.value.val) (rankPayload.eq_def I b fit H root size n valid i)
  dsimp only at first
  rw [bounded_label_value] at first
  rw [first]
  rw [rank_scalar_value I _ size valid.2.1,
    vertex_at_value H (global_large I b) (Bridge.vertices I) root valid.1 i.val (by rw [←valid.2.2];exact i.isLt)]

theorem rank_payload_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (root : Word (globalWidth I b)) (size n : Nat) (valid : RankInput I b H root size n) (i : Fin n) :
    (rankPayload I b fit H root size n valid i).bitOperations≤(23*n+43)*fee (globalWidth I b) := by
  have hi : i.val<(Bridge.vertices I).length:=by rw [←valid.2.2];exact i.isLt
  have ve:=vertex_at_value H (global_large I b) (Bridge.vertices I) root valid.1 i.val hi
  have vb:=(Preparation1A.vertices_bound I b fit (buildCache I).value (Bridge.vertices I) rfl)
    _ (List.getElem_mem hi)
  have scalar:=rank_scalar_cost I b size valid.2.1 (vertexAt H (global_large I b) root i.val).value (by rw [ve];exact vb)
  change (vertexAt H (global_large I b) root i.val).bitOperations+_+4*fee (globalWidth I b)≤_
  rw [vertex_at_cost]
  have grow:=Nat.mul_le_mul_right (fee (globalWidth I b)) (Nat.mul_le_mul_left 23 (Nat.le_of_lt i.isLt))
  simp only [Nat.add_mul,Nat.mul_assoc] at scalar grow ⊢
  omega

end StoredPreparation
end Ohlc
