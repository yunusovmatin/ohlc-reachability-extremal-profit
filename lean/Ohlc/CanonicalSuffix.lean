import Ohlc.CanonicalPipeline
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

/-- This charged traversal is a diagnostic entry point for the recursive suffix
    invariant. The production deduplicator follows one tail per recursive call. -/
def suffixPointer {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → BitWork (Word q)
  | 0,ptr=>⟨ptr,4*fee q⟩
  | n+1,ptr=>let read:=getVertex H large ptr
             let tail:=suffixPointer H large n read.value.2
             ⟨tail.value,read.bitOperations+tail.bitOperations+6*fee q⟩

theorem suffix_pointer_rep {q : Nat} (H : Heap q) (large : 12<2^q) (pref suffix : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr (pref++suffix)) :
    VerticesRep H large (suffixPointer H large pref.length ptr).value suffix := by
  induction pref generalizing ptr with
  | nil=>exact rep
  | cons v pref ih=>
    have h:=vertices_head H large ptr v (pref++suffix) rep
    exact ih _ h.2

theorem suffix_pointer_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) :
    (suffixPointer H large n ptr).bitOperations=(23*n+4)*fee q := by
  induction n generalizing ptr with
  | zero=>rfl
  | succ n ih=>dsimp only [suffixPointer]; rw [get_vertex_cost,ih]; simp only [Nat.mul_add,Nat.add_mul]; omega

theorem unique_erase_earlier {α : Type} [DecidableEq α] (pref suffix : List α) (x : α) (later : x∈suffix) :
    Bridge.unique (pref++x::suffix)=Bridge.unique (pref++suffix) := by
  induction pref with
  | nil=>simp only [List.nil_append,Bridge.unique,if_pos ((Bridge.mem_unique suffix x).mpr later)]
  | cons v pref ih=>simp only [List.cons_append,Bridge.unique,ih]

theorem recursive_remaining_decreases (n : Nat) : n<n+1 := by omega

def suffixCursor {q : Nat} (H : Heap q) (large : 12<2^q) (pref suffix : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr (pref++suffix)) (all : ∀v∈pref++suffix,VertexFits q v) :
    VertexCursor H large (suffixPointer H large pref.length ptr).value suffix.length :=
  ⟨suffix,rfl,suffix_pointer_rep H large pref suffix ptr rep,fun v hv=>all v (List.mem_append_right pref hv)⟩

/-- Every recursion suffix has the exact canonical order, not only an equivalent
    vertex set. The untouched prefix and full original list are framed by Extension. -/
theorem every_suffix_invariant {q : Nat} (H : Heap q) (large : 12<2^q) (pref suffix : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr (pref++suffix)) (all : ∀v∈pref++suffix,VertexFits q v)
    (room : H.next+(pref++suffix).length<2^q) :
    let run:=dedupStored H large suffix.length (suffixPointer H large pref.length ptr).value
      (suffixCursor H large pref suffix ptr rep all) (by simp only [List.length_append] at room; omega)
    VerticesRep run.result.heap large run.result.value.1 (Bridge.unique suffix) ∧
    run.result.value.2=(Bridge.unique suffix).length ∧
    (Bridge.unique suffix).Nodup ∧
    (∀v,v∈Bridge.unique suffix → v∈pref++suffix) ∧
    VerticesRep run.result.heap large ptr (pref++suffix) ∧
    Extension H run.result.heap ∧
    run.result.heap.next=H.next+(Bridge.unique suffix).length ∧
    run.result.heap.allocatedWords=H.allocatedWords+7*(Bridge.unique suffix).length ∧
    run.result.bitOperations≤(50*suffix.length^2+150*suffix.length+4)*fee q := by
  let run:=dedupStored H large suffix.length (suffixPointer H large pref.length ptr).value
    (suffixCursor H large pref suffix ptr rep all) (by simp only [List.length_append] at room; omega)
  have pr:=suffix_pointer_rep H large pref suffix ptr rep
  have count:=run.count_exact suffix pr rfl
  exact ⟨run.represented suffix pr rfl,count,Bridge.unique_nodup suffix,
    fun v hv=>List.mem_append_right pref ((Bridge.mem_unique suffix v).mp hv),
    vertices_rep_extension run.extended large ptr _ rep,run.extended,
    run.next_eq.trans (congrArg (H.next+·) count),
    run.words_eq.trans (congrArg (fun n=>H.allocatedWords+7*n) count),run.charge⟩

theorem discarded_exact {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n : Nat)
    (cursor : VertexCursor H large source n) (room : H.next+n<2^q) :
    let run:=dedupStored H large n source cursor room
    run.result.value.2+(n-run.result.value.2)=n ∧
    run.result.heap.next-H.next=run.result.value.2 ∧
    run.result.heap.allocatedWords-H.allocatedWords=7*run.result.value.2 := by
  let run:=dedupStored H large n source cursor room
  have count:=run.count_le
  have a:=run.next_eq; have b:=run.words_eq
  change run.result.value.2+(n-run.result.value.2)=n ∧
    run.result.heap.next-H.next=run.result.value.2 ∧
    run.result.heap.allocatedWords-H.allocatedWords=7*run.result.value.2
  exact ⟨by omega,by omega,by omega⟩

end CanonicalArena
end Ohlc
