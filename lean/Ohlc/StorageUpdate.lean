import Ohlc.StorageInitialise

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

theorem row_rep_congr {q n : Nat} (H : Heap q) (r : Word q) (dim : Dimension q n)
    (v w : Fin n → Weight) (rep : RowRep H r dim v) (eq : ∀j,v j=w j) : RowRep H r dim w :=
  ⟨rep.live,rep.kind,rep.length,fun j => (rep.contents j).trans (eq j)⟩

def editRow {q n : Nat} (H : Heap q) (r : Word q) (dim : Dimension q n) (j : Fin n) (w : Wire q)
    (k : Fin n) : BitWork (Wire q) :=
  let old := readWire H r dim k
  ⟨if k=j then w else old.value,old.bitOperations+fee q⟩

def editOuter {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (i : Fin n) (r : Word q)
    (k : Fin n) : BitWork (Word q) :=
  let old := readWord H p (payloadOffset dim k)
  ⟨if k=i then r else old.value,old.bitOperations+fee q⟩

def updateMatrix {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : Action q (Word q) :=
  let pointer := readWord H p (payloadOffset dim i)
  let old := readWire H pointer.value dim j
  let best := chooseWire old.value w
  let r := makeRow H dim (by omega) (editRow H pointer.value dim j best.value)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  ⟨o.value,o.heap,pointer.bitOperations+old.bitOperations+best.bitOperations+r.bitOperations+o.bitOperations+6*fee q⟩

theorem edit_row_cost {q n : Nat} (H : Heap q) (r : Word q) (dim : Dimension q n) (j : Fin n) (w : Wire q) :
    ∀k,(editRow H r dim j w k).bitOperations≤4*fee q := by intro k; dsimp only [editRow,readWire,readWord]; omega

theorem edit_outer_cost {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (i : Fin n) (r : Word q) :
    ∀k,(editOuter H p dim i r k).bitOperations≤2*fee q := by intro k; dsimp only [editOuter,readWord]; omega

theorem update_next {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : (updateMatrix H p dim room i j w).heap.next=H.next+2 := by
  dsimp only [updateMatrix,makeOuter,makeRow]; rw [allocate_next,allocate_next]

theorem update_words {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) :
    (updateMatrix H p dim room i j w).heap.allocatedWords=H.allocatedWords+3*n+4 := by
  dsimp only [updateMatrix]; rw [make_outer_words,make_row_words]; omega

theorem update_extension {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : Extension H (updateMatrix H p dim room i j w).heap := by
  dsimp only [updateMatrix,makeRow,makeOuter]
  exact extension_trans (allocate_extension _ _ _ _ _ _) (allocate_extension _ _ _ _ _ _)

theorem update_cost {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : (updateMatrix H p dim room i j w).bitOperations≤(24*n+40)*fee q := by
  let pointer := readWord H p (payloadOffset dim i)
  let old := readWire H pointer.value dim j
  let best := chooseWire old.value w
  let r := makeRow H dim (show H.next+1<2^q by omega) (editRow H pointer.value dim j best.value)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  have rc : r.bitOperations≤(2*n)*(4*fee q+4*fee q)+5*fee q :=
    make_row_cost _ _ _ _ (4*fee q) (edit_row_cost _ _ _ _ _)
  have oc : o.bitOperations≤n*(2*fee q+2*fee q)+5*fee q :=
    make_outer_cost _ _ _ _ (2*fee q) (edit_outer_cost _ _ _ _ _)
  change pointer.bitOperations+old.bitOperations+best.bitOperations+r.bitOperations+o.bitOperations+6*fee q≤_
  dsimp only [pointer,old,best,readWord,readWire,chooseWire]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q),
    Nat.mul_left_comm n 4 (fee q)] at rc oc ⊢
  omega

theorem update_rep {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (D : Dense n) (rep : MatrixRep H p dim D) (i j : Fin n) (w : Wire q) :
    MatrixRep (updateMatrix H p dim room i j w).heap (updateMatrix H p dim room i j w).value dim
      (Scatter.setCell D i j (choose (entries D i j) (decodeWire w))) := by
  let pointer := readWord H p (payloadOffset dim i)
  let old := readWire H pointer.value dim j
  let best := chooseWire old.value w
  let r := makeRow H dim (show H.next+1<2^q by omega) (editRow H pointer.value dim j best.value)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  let changed := Scatter.setCell D i j (choose (entries D i j) (decodeWire w))
  have bestValue : decodeWire best.value=choose (entries D i j) (decodeWire w) := by
    rw [choose_wire_value]
    exact congrArg (fun x => choose x (decodeWire w)) ((rep.rows i).contents j)
  have row : RowRep r.heap r.value dim (fun k => entries changed i k) := by
    apply row_rep_congr _ _ _ _ _ (make_row_rep H dim _ _)
    intro k
    by_cases eq : k=j
    · subst k
      simp only [editRow,if_pos rfl,changed,Scatter.set_cell_entry,true_and]
      exact bestValue
    · simp only [editRow,if_neg eq,readWire,readWord]
      rw [show entries changed i k=entries D i k by simp only [changed,Scatter.set_cell_entry,true_and,eq,if_false]]
      exact (rep.rows i).contents k
  have rows : ∀k,RowRep r.heap (editOuter H p dim i r.value k).value dim (fun x => entries changed k x) := by
    intro k
    by_cases eq : k=i
    · subst k; simp only [editOuter,if_pos rfl]; exact row
    · simp only [editOuter,if_neg eq,readWord]
      have unchanged : RowRep r.heap (rowPointer H p dim k) dim (fun j => entries D k j) := row_rep_extension (allocate_extension _ _ _ _ _ _) _ dim _ (rep.rows k)
      apply row_rep_congr _ _ _ _ _ unchanged
      intro x
      simp only [changed,Scatter.set_cell_entry,eq,false_and,if_false]
  change MatrixRep o.heap o.value dim changed
  exact make_outer_rep r.heap dim _ _ changed rows

theorem update_value {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (D : Dense n) (rep : MatrixRep H p dim D) (i j : Fin n) (w : Wire q) :
    matrixValue (updateMatrix H p dim room i j w).heap (updateMatrix H p dim room i j w).value dim=
      Scatter.setCell D i j (choose (entries D i j) (decodeWire w)) :=
  matrix_rep_value _ _ _ _ (update_rep H p dim room D rep i j w)

theorem update_shares_other_rows {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j k : Fin n) (different : k≠i) (w : Wire q) :
    rowPointer (updateMatrix H p dim room i j w).heap (updateMatrix H p dim room i j w).value dim k=
      rowPointer H p dim k := by
  dsimp only [updateMatrix,rowPointer,makeOuter,payloadOffset]
  rw [allocate_payload]
  simp only [editOuter,different,if_false,readWord,payloadOffset]

end Storage
end Ohlc
