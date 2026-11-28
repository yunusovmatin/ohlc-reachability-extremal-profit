import RankedStore.Indices

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def putIndex {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) : Action q (Word q):=
  let node:=putRef H large (indexWord dim i) tail room
  ⟨node.value,node.heap,node.bitOperations+4*fee q⟩

theorem put_index_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) (xs : List (Fin n)) (rep : IndexRep H large dim tail xs) :
    IndexRep (putIndex H large dim i tail room).heap large dim (putIndex H large dim i tail room).value (i::xs) :=
  .cons _ tail i xs (put_ref_node H large (indexWord dim i) tail room)
    (index_extension (put_ref_extension H large (indexWord dim i) tail room) large dim tail xs rep)

theorem put_index_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) : Extension H (putIndex H large dim i tail room).heap:=
  put_ref_extension H large (indexWord dim i) tail room

theorem put_index_next {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) : (putIndex H large dim i tail room).heap.next=H.next+1:=
  put_ref_next H large (indexWord dim i) tail room

theorem put_index_words {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) :
    (putIndex H large dim i tail room).heap.allocatedWords=H.allocatedWords+4:=put_ref_words H large (indexWord dim i) tail room

theorem put_index_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i : Fin n) (tail : Word q) (room : H.next+1<2^q) : (putIndex H large dim i tail room).bitOperations≤15*fee q := by
  have h:=put_ref_cost H large (indexWord dim i) tail room
  change _+4*fee q≤_;omega

theorem reference_insert_length {n : Nat} (q : Nat) (labels : Vector Nat n) (x : Fin n) (xs : List (Fin n)) :
    (NumericalBit.insert q labels x xs).value.length=xs.length+1 := by
  induction xs with
  | nil=>rfl
  | cons y ys ih=>
    dsimp only [NumericalBit.insert]
    split <;> dsimp only <;> simp only [List.length_cons,ih]

theorem reference_insert_true {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (x y : Fin n) (xs : List (Fin n)) (yes : (rankLe H labels dim x y).value=true) :
    (NumericalBit.insert q (labelView H labels dim) x (y::xs)).value=x::y::xs := by
  dsimp only [NumericalBit.insert]
  rw [←rank_le_value H labels dim x y,yes]
  rfl

theorem reference_insert_false {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (x y : Fin n) (xs : List (Fin n)) (no : (rankLe H labels dim x y).value=false) :
    (NumericalBit.insert q (labelView H labels dim) x (y::xs)).value=
      y::(NumericalBit.insert q (labelView H labels dim) x xs).value := by
  dsimp only [NumericalBit.insert]
  rw [←rank_le_value H labels dim x y,no]
  rfl

structure IndexResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (len nodes charge : Nat) where
  result : Action q (Word q)
  extended : Extension H result.heap
  next_le : result.heap.next≤H.next+nodes
  words_le : result.heap.allocatedWords≤H.allocatedWords+4*nodes
  valid : Valid result.heap large dim result.value len
  charged : result.bitOperations≤charge*fee q

structure Insertion {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (labels : Word q) (x : Fin n) (ptr : Word q) (m : Nat) where
  out : IndexResult H large dim (m+1) (m+1) (64*(m+1))
  exact : ∀xs : List (Fin n),xs.length=m→IndexRep H large dim ptr xs→
    IndexRep out.result.heap large dim out.result.value (NumericalBit.insert q (labelView H labels dim) x xs).value

def insertionCert {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (labels : Word q) (x : Fin n) (ptr : Word q) (m : Nat) (source : Valid H large dim ptr m)
    (result : Action q (Word q)) (ext : Extension H result.heap)
    (next : result.heap.next≤H.next+m+1) (words : result.heap.allocatedWords≤H.allocatedWords+4*(m+1))
    (cost : result.bitOperations≤64*(m+1)*fee q)
    (sem : ∀xs : List (Fin n),xs.length=m→IndexRep H large dim ptr xs→
      IndexRep result.heap large dim result.value (NumericalBit.insert q (labelView H labels dim) x xs).value) :
    Insertion H large dim labels x ptr m :=
  ⟨⟨result,ext,by omega,words,by
    obtain ⟨xs,len,rep⟩:=source
    exact ⟨(NumericalBit.insert q (labelView H labels dim) x xs).value,
      by rw [reference_insert_length,len],sem xs len rep⟩,cost⟩,sem⟩

attribute [irreducible] insertionCert

end RankedStore
end Ohlc
