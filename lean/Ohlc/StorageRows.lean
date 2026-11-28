import Ohlc.StorageRepresentation

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

def wireField {q n : Nat} (f : Fin n → BitWork (Wire q)) (k : Fin (2*n)) : BitWork (Word q) :=
  let i : Fin n := ⟨k.val/2,by have h := k.isLt; omega⟩
  let w := f i
  ⟨if k.val%2=0 then w.value.tag else w.value.payload,w.bitOperations+2*fee q⟩

theorem wire_field_even {q n : Nat} (f : Fin n → BitWork (Wire q)) (j : Fin n) :
    (wireField f ⟨2*j.val,by have h := j.isLt; omega⟩).value=(f j).value.tag := by
  have quot : (2*j.val)/2=j.val := by omega
  have rem : (2*j.val)%2=0 := by omega
  dsimp only [wireField]
  simp only [quot,rem,if_true]

theorem wire_field_odd {q n : Nat} (f : Fin n → BitWork (Wire q)) (j : Fin n) :
    (wireField f ⟨2*j.val+1,by have h := j.isLt; omega⟩).value=(f j).value.payload := by
  have quot : (2*j.val+1)/2=j.val := by omega
  have rem : (2*j.val+1)%2=1 := by omega
  dsimp only [wireField]
  simp only [quot,rem,Nat.one_ne_zero,if_false]

def makeRow {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Wire q)) : Action q (Word q) :=
  allocate H ⟨1,by dsimp [Dimension] at dim; omega⟩ (2*n) dim room (wireField f)

theorem make_row_rep {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Wire q)) : RowRep (makeRow H dim room f).heap (makeRow H dim room f).value dim
      (fun j => decodeWire (f j).value) := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [makeRow]; rw [allocate_id,allocate_next]; omega
  · dsimp only [makeRow]; rw [allocate_tag]
  · exact allocate_length _ _ _ _ _ _
  · intro j
    dsimp only [rowWire,makeRow]
    have even := allocate_payload H ⟨1,by dsimp [Dimension] at dim; omega⟩ (2*n) dim room (wireField f)
      ⟨2*j.val,by have h := j.isLt; omega⟩
    have odd := allocate_payload H ⟨1,by dsimp [Dimension] at dim; omega⟩ (2*n) dim room (wireField f)
      ⟨2*j.val+1,by have h := j.isLt; omega⟩
    change decodeWire ⟨_,_⟩=_
    rw [show tagOffset dim j=(⟨(2*j.val)+2,by dsimp [Dimension] at dim; have h := j.isLt; omega⟩ : Word q) from rfl,
      show valueOffset dim j=(⟨(2*j.val+1)+2,by dsimp [Dimension] at dim; have h := j.isLt; omega⟩ : Word q) from rfl,
      even,odd,wire_field_even,wire_field_odd]

theorem make_row_cost {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Wire q)) (B : Nat) (bound : ∀i,(f i).bitOperations≤B) :
    (makeRow H dim room f).bitOperations≤(2*n)*(B+4*fee q)+5*fee q := by
  have fields : ∀k,(wireField f k).bitOperations≤B+2*fee q := by
    intro k; have h := bound (⟨k.val/2,by have h := k.isLt; omega⟩ : Fin n)
    dsimp only [wireField]; omega
  have alloc := allocate_cost H ⟨1,by dsimp [Dimension] at dim; omega⟩ (2*n) dim room (wireField f)
    (B+2*fee q) fields
  dsimp only [makeRow]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q),Nat.mul_left_comm n 4 (fee q)] at alloc ⊢
  omega

def makeOuter {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Word q)) : Action q (Word q) :=
  allocate H ⟨2,by dsimp [Dimension] at dim; omega⟩ n (by dsimp [Dimension] at dim; omega) room f

theorem make_outer_rep {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Word q)) (D : Dense n)
    (rows : ∀i,RowRep H (f i).value dim (fun j => entries D i j)) :
    MatrixRep (makeOuter H dim room f).heap (makeOuter H dim room f).value dim D := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [makeOuter]; rw [allocate_id,allocate_next]; omega
  · dsimp only [makeOuter]; rw [allocate_tag]
  · exact allocate_length _ _ _ _ _ _
  · intro i
    dsimp only [rowPointer,makeOuter,payloadOffset]
    rw [allocate_payload]
    exact row_rep_extension (allocate_extension _ _ _ _ _ _) _ dim _ (rows i)

theorem make_outer_cost {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Word q)) (B : Nat) (bound : ∀i,(f i).bitOperations≤B) :
    (makeOuter H dim room f).bitOperations≤n*(B+2*fee q)+5*fee q :=
  allocate_cost _ _ _ _ _ _ B bound

theorem make_row_words {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Wire q)) :
    (makeRow H dim room f).heap.allocatedWords=H.allocatedWords+2*n+2 := allocate_words _ _ _ _ _ _

theorem make_outer_words {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+1<2^q)
    (f : Fin n → BitWork (Word q)) :
    (makeOuter H dim room f).heap.allocatedWords=H.allocatedWords+n+2 := allocate_words _ _ _ _ _ _

end Storage
end Ohlc
