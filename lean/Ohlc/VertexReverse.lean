import Ohlc.VertexFilterLoop

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def VertexCursor {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat) : Prop :=
  ∃xs,xs.length=n ∧ VerticesRep H large ptr xs ∧ ∀v∈xs,VertexFits q v

theorem vertex_cursor_head {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n : Nat)
    (cert : VertexCursor H large ptr (n+1)) : VertexFits q (getVertex H large ptr).value.1 ∧
      VertexCursor H large (getVertex H large ptr).value.2 n := by
  obtain ⟨xs,len,rep,all⟩:=cert
  cases xs with
  | nil => simp at len
  | cons v vs =>
    have h:=vertices_head H large ptr v vs rep
    exact ⟨by rw [h.1]; exact all v List.mem_cons_self,
      vs,by simp only [List.length_cons] at len; omega,h.2,fun x hx=>all x (List.mem_cons_of_mem v hx)⟩

theorem vertex_cursor_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (n : Nat) (cert : VertexCursor H large ptr n) : VertexCursor J large ptr n := by
  obtain ⟨xs,len,rep,all⟩:=cert
  exact ⟨xs,len,vertices_rep_extension ext large ptr xs rep,all⟩

structure ReverseStage {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n : Nat) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+n
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*n
  extended : Extension H result.heap
  represented : ∀xs,VerticesRep H large source xs → xs.length=n → ∀zs,VerticesRep H large tail zs →
    VerticesRep result.heap large result.value (xs.reverse++zs)
  charge : result.bitOperations≤(80*n+4)*fee q

def assembleReverse {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n : Nat) (tail : Word q)
    (read : BitWork (Vertex × Word q)) (read_eq : read=getVertex H large source)
    (node : StoredVertexStage H large read.value.1 tail)
    (rest : ReverseStage node.result.heap large read.value.2 n node.result.value) : ReverseStage H large source (n+1) tail :=
  ⟨⟨rest.result.value,rest.result.heap,read.bitOperations+node.result.bitOperations+rest.result.bitOperations+10*fee q⟩,
    by rw [rest.next_eq,node.next_eq]; omega,
    by rw [rest.words_eq,node.words_eq]; omega,
    @extension_trans q H node.result.heap rest.result.heap node.extended rest.extended,
    by
      intro xs rep len zs zrep
      cases xs with
      | nil => simp at len
      | cons v vs =>
        have h:=vertices_head H large source v vs rep
        rw [←read_eq] at h
        have size : vs.length=n := by simp only [List.length_cons] at len; omega
        have tailrep:=node.represented zs zrep
        have suffix:=vertices_rep_extension node.extended large read.value.2 vs h.2
        have r:=rest.represented vs suffix size _ tailrep
        simpa [List.reverse_cons,List.append_assoc,h.1] using r,
    by
      have nodeCost:=node.charge; have restCost:=rest.charge
      have r : read.bitOperations=17*fee q := by rw [read_eq,get_vertex_cost]
      rw [r]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleReverse

def reverseStored {q : Nat} (H : Heap q) (large : 12<2^q) : (n : Nat) → (source : Word q) →
    VertexCursor H large source n → (tail : Word q) → H.next+n<2^q → ReverseStage H large source n tail
  | 0,source,_,tail,_ => ⟨⟨tail,H,4*fee q⟩,by simp,by simp,extension_refl H,
      by intro xs rep len zs zrep; have eq:=List.length_eq_zero_iff.mp len; subst xs; exact zrep,by simp⟩
  | n+1,source,cert,tail,room =>
    let read:=getVertex H large source
    let head:=vertex_cursor_head H large source n cert
    let node:=storedVertexStage H large read.value.1 head.1 tail (by omega)
    let suffix:=vertex_cursor_extension node.extended large read.value.2 n head.2
    let rest:=reverseStored node.result.heap large n read.value.2 suffix node.result.value (by rw [node.next_eq]; omega)
    assembleReverse H large source n tail read rfl node rest

attribute [irreducible] reverseStored

theorem filtered_cursor (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    VertexCursor (fullFilter I b fit raw).state.heap (global_large I b) (fullFilter I b fit raw).state.output
      (fullFilter I b fit raw).state.accepted := by
  have rep:=full_filter_stack I b fit raw
  refine ⟨_,?_,rep.1,?_⟩
  · rw [List.length_reverse,rep.2]
  · intro v hv
    have member : v∈(Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v)) := List.mem_reverse.mp hv
    exact fields_vertex_fits I b fit v (vertex_candidate_fields I v (List.mem_filter.mp member).1)

end VertexArena
end Ohlc
