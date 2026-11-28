import MatrixStore.Interface

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

structure RefNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr row next : Word q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=7
  length : (H.memory ptr ⟨1,by omega⟩).val=2
  row : H.memory ptr ⟨2,by omega⟩=row
  tail : H.memory ptr ⟨3,by omega⟩=next

def putRef {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) : Action q (Word q):=
  allocate H ⟨7,by omega⟩ 2 (by omega) room (fun i=>⟨if i.val=0 then row else next,fee q⟩)

def getRef {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Word q×Word q):=
  let a:=readWord H ptr ⟨2,by omega⟩
  let b:=readWord H ptr ⟨3,by omega⟩
  ⟨(a.value,b.value),a.bitOperations+b.bitOperations+4*fee q⟩

theorem get_ref_exact {q : Nat} (H : Heap q) (large : 12<2^q) (ptr row next : Word q)
    (rep : RefNode H large ptr row next) : (getRef H large ptr).value=(row,next) := by
  dsimp only [getRef,readWord];rw [rep.row,rep.tail]

theorem get_ref_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getRef H large ptr).bitOperations=6*fee q := by dsimp only [getRef,readWord];omega

theorem put_ref_node {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) :
    RefNode (putRef H large row next room).heap large (putRef H large row next room).value row next := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · dsimp only [putRef];rw [allocate_id,allocate_next];omega
  · dsimp only [putRef];rw [allocate_tag]
  · exact allocate_length H _ _ _ room _
  · exact allocate_payload H (⟨7,by omega⟩ : Word q) 2 (by omega) room
      (fun i : Fin 2=>(⟨if i.val=0 then row else next,fee q⟩ : BitWork (Word q))) (0 : Fin 2)
  · exact allocate_payload H (⟨7,by omega⟩ : Word q) 2 (by omega) room
      (fun i : Fin 2=>(⟨if i.val=0 then row else next,fee q⟩ : BitWork (Word q))) (1 : Fin 2)

theorem put_ref_extension {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) :
    Extension H (putRef H large row next room).heap:=allocate_extension H _ _ _ room _

theorem put_ref_next {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) :
    (putRef H large row next room).heap.next=H.next+1:=allocate_next H _ _ _ room _

theorem put_ref_words {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) :
    (putRef H large row next room).heap.allocatedWords=H.allocatedWords+4:=allocate_words H _ _ _ room _

theorem put_ref_cost {q : Nat} (H : Heap q) (large : 12<2^q) (row next : Word q) (room : H.next+1<2^q) :
    (putRef H large row next room).bitOperations≤11*fee q := by
  have h:=allocate_cost H (⟨7,by omega⟩ : Word q) 2 (by omega) room
    (fun i : Fin 2=>(⟨if i.val=0 then row else next,fee q⟩ : BitWork (Word q))) (fee q) (fun _=>Nat.le_refl _)
  dsimp only [putRef];omega

theorem ref_node_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr row next : Word q) (rep : RefNode H large ptr row next) : RefNode J large ptr row next :=
  ⟨Nat.lt_of_lt_of_le rep.live ext.next,(congrArg Fin.val (ext.frame ptr rep.live _)).trans rep.tag,
    (congrArg Fin.val (ext.frame ptr rep.live _)).trans rep.length,
    (ext.frame ptr rep.live _).trans rep.row,(ext.frame ptr rep.live _).trans rep.tail⟩

inductive RowsRep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (D : Fin n→Fin n→Weight) : Word q→List (Fin n)→Prop where
  | nil : RowsRep H large dim D (zeroWord q) []
  | cons (ptr row tail : Word q) (i : Fin n) (xs : List (Fin n))
      (node : RefNode H large ptr row tail) (rep : RowRep H row dim (D i))
      (rest : RowsRep H large dim D tail xs) : RowsRep H large dim D ptr (i::xs)

theorem rows_extension {q n : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (dim : Dimension q n) (D : Fin n→Fin n→Weight) (ptr : Word q) (xs : List (Fin n))
    (rep : RowsRep H large dim D ptr xs) : RowsRep J large dim D ptr xs := by
  induction rep with
  | nil=>exact .nil
  | cons ptr row tail i xs node rep rest ih=>
    exact .cons ptr row tail i xs (ref_node_extension ext large ptr row tail node)
      (row_rep_extension ext row dim (D i) rep) ih

def atRow {q : Nat} (H : Heap q) (large : 12<2^q) : Word q→Nat→BitWork (Word q)
  | ptr,0=>let x:=getRef H large ptr;⟨x.value.1,x.bitOperations+2*fee q⟩
  | ptr,k+1=>
    let x:=getRef H large ptr
    let tail:=atRow H large x.value.2 k
    ⟨tail.value,x.bitOperations+tail.bitOperations+2*fee q⟩

theorem at_row_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (k : Nat) :
    (atRow H large ptr k).bitOperations=8*(k+1)*fee q := by
  induction k generalizing ptr with
  | zero=>dsimp only [atRow];rw [get_ref_cost];omega
  | succ k ih=>dsimp only [atRow];rw [get_ref_cost,ih];simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one];omega

theorem at_row_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (D : Fin n→Fin n→Weight) (ptr : Word q) (xs : List (Fin n)) (rep : RowsRep H large dim D ptr xs)
    (k : Nat) (hk : k<xs.length) : RowRep H (atRow H large ptr k).value dim (D xs[k]) := by
  induction rep generalizing k with
  | nil=>simp at hk
  | cons ptr row tail i xs node rowrep rest ih=>
    have read:=get_ref_exact H large ptr row tail node
    cases k with
    | zero=>simpa only [atRow,read,List.getElem_cons_zero] using rowrep
    | succ k=>simpa only [atRow,read,List.getElem_cons_succ] using ih k (by simp only [List.length_cons] at hk;omega)

end MatrixStore
end Ohlc
