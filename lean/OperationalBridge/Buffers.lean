import Preparation1A

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace PreparationBridge
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- A stored-source payload read, selection and cursor arithmetic. -/
def appendField {q : Nat} (H : Heap q) (leftPtr rightPtr : Word q)
    (a n : Nat) (space : a+n+2<2^q) (i : Fin (a+n)) : BitWork (Word q) :=
  if h : i.val<a then
    let r:=readWord H leftPtr ⟨i.val+2,by omega⟩
    ⟨r.value,r.bitOperations+4*fee q⟩
  else
    let r:=readWord H rightPtr ⟨i.val-a+2,by have hi:=i.isLt; omega⟩
    ⟨r.value,r.bitOperations+4*fee q⟩

theorem append_field_cost {q : Nat} (H : Heap q) (leftPtr rightPtr : Word q)
    (a n : Nat) (space : a+n+2<2^q) (i : Fin (a+n)) :
    (appendField H leftPtr rightPtr a n space i).bitOperations=5*fee q := by
  unfold appendField
  split <;> dsimp only [readWord] <;> omega

/-- Preparation-specific preallocated rank/reference buffer. The sources are
    stored segments; no native content list is an executable argument. -/
def appendRanks {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (a n : Nat) (space : a+n+2<2^q)
    (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨4,large⟩ (a+n) space room (appendField H leftPtr rightPtr a n space)

theorem append_ranks_next {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (a n : Nat) (space : a+n+2<2^q)
    (room : H.next+1<2^q) :
    (appendRanks H large leftPtr rightPtr a n space room).heap.next=H.next+1 :=
  allocate_next H _ _ _ room _

theorem append_ranks_words {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (a n : Nat) (space : a+n+2<2^q)
    (room : H.next+1<2^q) :
    (appendRanks H large leftPtr rightPtr a n space room).heap.allocatedWords=
      H.allocatedWords+a+n+2 := by
  dsimp only [appendRanks]; rw [allocate_words]; omega

theorem append_ranks_extension {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (a n : Nat) (space : a+n+2<2^q)
    (room : H.next+1<2^q) :
    Extension H (appendRanks H large leftPtr rightPtr a n space room).heap :=
  allocate_extension H _ _ _ room _

theorem append_ranks_cost {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (a n : Nat) (space : a+n+2<2^q)
    (room : H.next+1<2^q) :
    (appendRanks H large leftPtr rightPtr a n space room).bitOperations≤
      (7*(a+n)+5)*fee q := by
  have h:=allocate_cost H ⟨4,large⟩ (a+n) space room
    (appendField H leftPtr rightPtr a n space) (5*fee q)
    (fun i=>Nat.le_of_eq (append_field_cost H leftPtr rightPtr a n space i))
  dsimp only [appendRanks]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_left_comm a 5 (fee q),Nat.mul_left_comm n 5 (fee q),
    Nat.mul_left_comm a 2 (fee q),Nat.mul_left_comm n 2 (fee q)] at h ⊢
  omega

theorem append_ranks_rep {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (initial xs : List Nat)
    (sa : initial.length+2<2^q) (sx : xs.length+2<2^q)
    (space : initial.length+xs.length+2<2^q) (room : H.next+1<2^q)
    (ka kx : Nat) (ra : RankRep H leftPtr initial sa ka) (rx : RankRep H rightPtr xs sx kx) :
    RankRep (appendRanks H large leftPtr rightPtr initial.length xs.length space room).heap
      (appendRanks H large leftPtr rightPtr initial.length xs.length space room).value
      (initial++xs) (by simpa only [List.length_append] using space) 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [appendRanks]; rw [allocate_id,allocate_next]; omega
  · dsimp only [appendRanks]; rw [allocate_tag]
  · dsimp only [appendRanks]; rw [allocate_length,List.length_append]
  · intro i
    have hi : i.val<initial.length+xs.length:=by simpa only [List.length_append] using i.isLt
    have item:=allocate_payload H ⟨4,large⟩ (initial.length+xs.length) space room (appendField H leftPtr rightPtr initial.length xs.length space) ⟨i.val,hi⟩
    change ((appendRanks H large leftPtr rightPtr initial.length xs.length space room).heap.memory
      (appendRanks H large leftPtr rightPtr initial.length xs.length space room).value
      ⟨i.val+2,by omega⟩).val=(initial++xs)[i.val]
    dsimp only [appendRanks]
    rw [item]
    dsimp only [appendField]
    split
    · rename_i less
      change (H.memory leftPtr ⟨i.val+2,by omega⟩).val=_
      rw [ra.contents ⟨i.val,less⟩,List.getElem_append_left less]
    · rename_i more
      change (H.memory rightPtr ⟨i.val-initial.length+2,by omega⟩).val=_
      rw [rx.contents ⟨i.val-initial.length,by omega⟩,List.getElem_append_right (by omega)]

/-- Exact packLoop refinement, including an arbitrary initial accumulator.
    Lists are only specification arguments to this theorem. -/
theorem append_ranks_pack_loop {q : Nat} (H : Heap q) (large : 4<2^q)
    (leftPtr rightPtr : Word q) (initial xs : List Nat)
    (sa : initial.length+2<2^q) (sx : xs.length+2<2^q)
    (space : initial.length+xs.length+2<2^q) (room : H.next+1<2^q)
    (ka kx : Nat) (ra : RankRep H leftPtr initial sa ka) (rx : RankRep H rightPtr xs sx kx) :
    (packedRankValue (appendRanks H large leftPtr rightPtr initial.length xs.length space room).heap
      (appendRanks H large leftPtr rightPtr initial.length xs.length space room).value
      (initial.length+xs.length) space).toArray=
        (NumericalBit.packLoop q natWidth xs initial.toArray).value := by
  have rep:=append_ranks_rep H large leftPtr rightPtr initial xs sa sx space room ka kx ra rx
  have vec : packedRankValue (appendRanks H large leftPtr rightPtr initial.length xs.length space room).heap
      (appendRanks H large leftPtr rightPtr initial.length xs.length space room).value
      (initial.length+xs.length) space=Vector.cast (show (initial++xs).length=initial.length+xs.length from List.length_append)
        (⟨(initial++xs).toArray,by simp⟩ : Vector Nat (initial++xs).length) := by
    apply Vector.ext
    intro i hi
    have h:=rep.contents ⟨i,by simpa only [List.length_append] using hi⟩
    simpa [packedRankValue] using h
  rw [vec,NumericalBit.pack_loop_value]
  apply Array.ext'
  simp [Array.toArrayAux_eq]

/-- Copies an existing rank buffer; no native list is serialised here. -/
def copyRanks {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (n : Nat)
    (space : n+2<2^q) (room : H.next+1<2^q) : Action q (Word q) :=
  packStoredRanks H large p n space room

theorem copy_ranks_rep {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q)
    (xs : List Nat) (space : xs.length+2<2^q) (room : H.next+1<2^q)
    (kind : Nat) (rep : RankRep H p xs space kind) :
    RankRep (copyRanks H large p xs.length space room).heap
      (copyRanks H large p xs.length space room).value xs space 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [copyRanks,packStoredRanks]; rw [allocate_id,allocate_next]; omega
  · dsimp only [copyRanks,packStoredRanks]; rw [allocate_tag]
  · exact allocate_length H ⟨4,large⟩ xs.length space room _
  · intro i
    dsimp only [copyRanks,packStoredRanks]
    rw [allocate_payload]
    exact rep.contents i

theorem copy_ranks_pack {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q)
    (xs : List Nat) (space : xs.length+2<2^q) (room : H.next+1<2^q)
    (kind : Nat) (rep : RankRep H p xs space kind) :
    (packedRankValue (copyRanks H large p xs.length space room).heap
      (copyRanks H large p xs.length space room).value xs.length space).toArray=
        (NumericalBit.pack q natWidth xs).value := by
  have r:=copy_ranks_rep H large p xs space room kind rep
  rw [NumericalBit.pack_value]
  apply Array.ext
  · simp [packedRankValue]
  · intro i h1 h2
    have h:=r.contents ⟨i,by simpa using h2⟩
    simpa [packedRankValue] using h

theorem copy_ranks_cost {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (n : Nat)
    (space : n+2<2^q) (room : H.next+1<2^q) :
    (copyRanks H large p n space room).bitOperations≤(3*n+5)*fee q :=
  pack_stored_ranks_cost _ _ _ _ _ _

end PreparationBridge
end Ohlc
