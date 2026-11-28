import WitnessDag
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc.ProvenanceB
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Persistent overwrite for an owner pointer. Unlike updateMatrix, this does
not minimise the pointer payload. The signed gain decides ownership elsewhere.
Allocation, unchanged-row sharing, row copying and outer copying are explicit. -/
def overwriteMatrix {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : Action q (Word q) :=
  let pointer := readWord H p (payloadOffset dim i)
  let r := makeRow H dim (by omega) (editRow H pointer.value dim j w)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  ⟨o.value,o.heap,pointer.bitOperations+r.bitOperations+o.bitOperations+6*fee q⟩

theorem overwrite_next {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : (overwriteMatrix H p dim room i j w).heap.next=H.next+2 := by
  dsimp only [overwriteMatrix,makeOuter,makeRow]; rw [allocate_next,allocate_next]

theorem overwrite_words {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) :
    (overwriteMatrix H p dim room i j w).heap.allocatedWords=H.allocatedWords+3*n+4 := by
  dsimp only [overwriteMatrix]; rw [make_outer_words,make_row_words]; omega

theorem overwrite_extension {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : Extension H (overwriteMatrix H p dim room i j w).heap := by
  dsimp only [overwriteMatrix,makeRow,makeOuter]
  exact extension_trans (allocate_extension _ _ _ _ _ _) (allocate_extension _ _ _ _ _ _)

theorem overwrite_cost {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j : Fin n) (w : Wire q) : (overwriteMatrix H p dim room i j w).bitOperations≤(24*n+32)*fee q := by
  let pointer := readWord H p (payloadOffset dim i)
  let r := makeRow H dim (show H.next+1<2^q by omega) (editRow H pointer.value dim j w)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  have rc : r.bitOperations≤(2*n)*(4*fee q+4*fee q)+5*fee q :=
    make_row_cost _ _ _ _ (4*fee q) (edit_row_cost _ _ _ _ _)
  have oc : o.bitOperations≤n*(2*fee q+2*fee q)+5*fee q :=
    make_outer_cost _ _ _ _ (2*fee q) (edit_outer_cost _ _ _ _ _)
  change pointer.bitOperations+r.bitOperations+o.bitOperations+6*fee q≤_
  dsimp only [pointer,readWord]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q),
    Nat.mul_left_comm n 4 (fee q)] at rc oc ⊢
  omega

theorem overwrite_rep {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (D : Dense n) (rep : MatrixRep H p dim D) (i j : Fin n) (w : Wire q) :
    MatrixRep (overwriteMatrix H p dim room i j w).heap (overwriteMatrix H p dim room i j w).value dim
      (Scatter.setCell D i j (decodeWire w)) := by
  let pointer := readWord H p (payloadOffset dim i)
  let r := makeRow H dim (show H.next+1<2^q by omega) (editRow H pointer.value dim j w)
  let o := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (editOuter H p dim i r.value)
  let changed := Scatter.setCell D i j (decodeWire w)
  have row : RowRep r.heap r.value dim (fun k => entries changed i k) := by
    apply row_rep_congr _ _ _ _ _ (make_row_rep H dim _ _)
    intro k
    by_cases eq : k=j
    · subst k
      simp only [editRow,changed,Scatter.set_cell_entry,true_and]
      rfl
    · simp only [editRow,if_neg eq,readWire,readWord]
      rw [show entries changed i k=entries D i k by simp only [changed,Scatter.set_cell_entry,true_and,eq,if_false]]
      exact (rep.rows i).contents k
  have rows : ∀k,RowRep r.heap (editOuter H p dim i r.value k).value dim (fun x => entries changed k x) := by
    intro k
    by_cases eq : k=i
    · subst k; simp only [editOuter]; exact row
    · simp only [editOuter,if_neg eq,readWord]
      have unchanged : RowRep r.heap (rowPointer H p dim k) dim (fun j => entries D k j) := row_rep_extension (allocate_extension _ _ _ _ _ _) _ dim _ (rep.rows k)
      apply row_rep_congr _ _ _ _ _ unchanged
      intro x
      simp only [changed,Scatter.set_cell_entry,eq,false_and,if_false]
  change MatrixRep o.heap o.value dim changed
  exact make_outer_rep r.heap dim _ _ changed rows


theorem overwrite_shares_other_rows {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n) (room : H.next+2<2^q)
    (i j k : Fin n) (different : k≠i) (w : Wire q) :
    rowPointer (overwriteMatrix H p dim room i j w).heap (overwriteMatrix H p dim room i j w).value dim k=
      rowPointer H p dim k := by
  dsimp only [overwriteMatrix,rowPointer,makeOuter,payloadOffset]
  rw [allocate_payload]
  simp only [editOuter,different,if_false,readWord,payloadOffset]


end Ohlc.ProvenanceB
