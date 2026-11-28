import Ohlc.StorageWords

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

def Dimension (q n : Nat) : Prop := 2*n+2<2^q

def payloadOffset {q n : Nat} (dim : Dimension q n) (i : Fin n) : Word q := ⟨i.val+2,by have h := i.isLt; dsimp [Dimension] at dim; omega⟩
def tagOffset {q n : Nat} (dim : Dimension q n) (i : Fin n) : Word q := ⟨2*i.val+2,by have h := i.isLt; dsimp [Dimension] at dim; omega⟩
def valueOffset {q n : Nat} (dim : Dimension q n) (i : Fin n) : Word q := ⟨2*i.val+3,by have h := i.isLt; dsimp [Dimension] at dim; omega⟩

def rowWire {q n : Nat} (H : Heap q) (row : Word q) (dim : Dimension q n) (j : Fin n) : Wire q :=
  ⟨H.memory row (tagOffset dim j),H.memory row (valueOffset dim j)⟩

def rowPointer {q n : Nat} (H : Heap q) (outer : Word q) (dim : Dimension q n) (i : Fin n) : Word q :=
  H.memory outer (payloadOffset dim i)

def matrixAt {q n : Nat} (H : Heap q) (outer : Word q) (dim : Dimension q n) (i j : Fin n) : Weight :=
  decodeWire (rowWire H (rowPointer H outer dim i) dim j)

def matrixValue {q n : Nat} (H : Heap q) (outer : Word q) (dim : Dimension q n) : Dense n := tabulate (matrixAt H outer dim)

structure Extension {q : Nat} (H J : Heap q) : Prop where
  next : H.next≤J.next
  frame : ∀s : Word q,s.val<H.next → ∀o,J.memory s o=H.memory s o

theorem extension_refl {q : Nat} (H : Heap q) : Extension H H := ⟨Nat.le_refl _,fun _ _ _ => rfl⟩

theorem extension_trans {q : Nat} {H J K : Heap q} (hj : Extension H J) (jk : Extension J K) : Extension H K := by
  refine ⟨Nat.le_trans hj.next jk.next,?_⟩
  intro s hs o
  have mono := hj.next
  rw [jk.frame s (by omega) o,hj.frame s hs o]

theorem allocate_extension {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) : Extension H (allocate H tag n space room f).heap :=
  ⟨by rw [allocate_next]; omega,allocate_frame H tag n space room f⟩

structure RowRep {q n : Nat} (H : Heap q) (row : Word q) (dim : Dimension q n) (values : Fin n → Weight) : Prop where
  live : row.val<H.next
  kind : (H.memory row (zeroWord q)).val=1
  length : (H.memory row ⟨1,by dsimp [Dimension] at dim; omega⟩).val=2*n
  contents : ∀j,decodeWire (rowWire H row dim j)=values j

structure MatrixRep {q n : Nat} (H : Heap q) (outer : Word q) (dim : Dimension q n) (D : Dense n) : Prop where
  live : outer.val<H.next
  kind : (H.memory outer (zeroWord q)).val=2
  length : (H.memory outer ⟨1,by dsimp [Dimension] at dim; omega⟩).val=n
  rows : ∀i,RowRep H (rowPointer H outer dim i) dim (fun j => entries D i j)

theorem row_rep_extension {q n : Nat} {H J : Heap q} (ext : Extension H J) (r : Word q) (dim : Dimension q n)
    (v : Fin n → Weight) (rep : RowRep H r dim v) : RowRep J r dim v := by
  have mono := ext.next
  refine ⟨by have h := rep.live; omega,?_,?_,?_⟩
  · rw [ext.frame r rep.live]; exact rep.kind
  · rw [ext.frame r rep.live]; exact rep.length
  · intro j; simp only [rowWire,ext.frame r rep.live]; exact rep.contents j

theorem matrix_rep_extension {q n : Nat} {H J : Heap q} (ext : Extension H J) (p : Word q) (dim : Dimension q n)
    (D : Dense n) (rep : MatrixRep H p dim D) : MatrixRep J p dim D := by
  have mono := ext.next
  refine ⟨by have h := rep.live; omega,?_,?_,?_⟩
  · rw [ext.frame p rep.live]; exact rep.kind
  · rw [ext.frame p rep.live]; exact rep.length
  · intro i
    simp only [rowPointer,ext.frame p rep.live]
    exact row_rep_extension ext _ dim _ (rep.rows i)

theorem matrix_rep_value {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (D : Dense n)
    (rep : MatrixRep H p dim D) : matrixValue H p dim=D := by
  have point : matrixAt H p dim=entries D := by
    funext i j
    exact (rep.rows i).contents j
  exact (congrArg tabulate point).trans (tabulate_entries D)

def readWire {q n : Nat} (H : Heap q) (r : Word q) (dim : Dimension q n) (j : Fin n) : BitWork (Wire q) :=
  let tag := readWord H r (tagOffset dim j)
  let data := readWord H r (valueOffset dim j)
  ⟨⟨tag.value,data.value⟩,tag.bitOperations+data.bitOperations+fee q⟩

def readCell {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (i j : Fin n) : BitWork Weight :=
  let row := readWord H p (payloadOffset dim i)
  let cell := readWire H row.value dim j
  ⟨decodeWire cell.value,row.bitOperations+cell.bitOperations+fee q⟩

theorem read_cell_value {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (D : Dense n)
    (rep : MatrixRep H p dim D) (i j : Fin n) : (readCell H p dim i j).value=entries D i j := (rep.rows i).contents j

theorem read_cell_cost {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (i j : Fin n) :
    (readCell H p dim i j).bitOperations=5*fee q := by simp only [readCell,readWire,readWord]; omega

end Storage
end Ohlc
