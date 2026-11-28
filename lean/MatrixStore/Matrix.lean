import MatrixStore.BuildRows

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem matrix_cost_combine (n B F R O : Nat)
    (rows : R≤n*((2*n)*(B+4*F)+28*F)+F)
    (outer : O≤n*(8*(n+1)*F+2*F)+5*F) :
    R+O+16*F≤2*n*n*B+(16*n*n+46*n+22)*F := by
  grind

/-- Complete allocation of n rows, n temporary row-reference nodes and the
    final reference outer. Callbacks may read source heaps captured by value;
    they return only encoded scalar weights, never supplied native matrices. -/
def materialise {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q)) : Action q (Word q):=
  let rows:=buildRows large dim f n (Nat.le_refl _) H (zeroWord q) (by omega)
  let outer:=makeOuter rows.heap dim (by rw [build_rows_next];omega) (fun i=>atRow rows.heap large rows.value i.val)
  ⟨outer.value,outer.heap,rows.bitOperations+outer.bitOperations+16*fee q⟩

theorem materialise_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q)) :
    Extension H (materialise H large dim room f).heap := by
  dsimp only [materialise]
  exact extension_trans (build_rows_extension large dim f n (Nat.le_refl _) H _ _)
    (allocate_extension _ _ _ _ _ _)

theorem materialise_next {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q)) :
    (materialise H large dim room f).heap.next=H.next+2*n+1 := by
  dsimp only [materialise,makeOuter];rw [allocate_next,build_rows_next]

theorem materialise_words {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q)) :
    (materialise H large dim room f).heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 := by
  dsimp only [materialise];rw [make_outer_words,build_rows_words]

theorem outer_rows_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (root : Word q) (D : Fin n→Fin n→Weight) (rep : RowsRep H large dim D root (List.finRange n))
    (room : H.next+1<2^q) :
    MatrixRep (makeOuter H dim room (fun i=>atRow H large root i.val)).heap
      (makeOuter H dim room (fun i=>atRow H large root i.val)).value dim (tabulate D) := by
  apply make_outer_rep H dim room (fun i=>atRow H large root i.val) (tabulate D)
  intro i
  have row:=at_row_rep H large dim D root (List.finRange n) rep i.val (by rw [List.length_finRange];exact i.isLt)
  have idx : (List.finRange n)[i.val]'(by rw [List.length_finRange];exact i.isLt)=i := by
    rw [List.getElem_finRange];apply Fin.ext;rfl
  rw [idx] at row
  simpa only [entries_tabulate] using row

attribute [local irreducible] buildRows

theorem materialise_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q)) :
    MatrixRep (materialise H large dim room f).heap (materialise H large dim room f).value dim
      (tabulate (fun i j=>decodeWire (f i j).value)) := by
  let rows:=buildRows large dim f n (Nat.le_refl _) H (zeroWord q) (show H.next+2*n<2^q by omega)
  have rep:=build_rows_rep large dim f n (Nat.le_refl _) H (zeroWord q) (show H.next+2*n<2^q by omega)
    [] RowsRep.nil
  rw [List.append_nil,below_full] at rep
  have result:=outer_rows_rep rows.heap large dim rows.value (fun i j=>decodeWire (f i j).value) rep
    (by dsimp only [rows];rw [build_rows_next];omega)
  rw [materialise.eq_def]
  dsimp only
  exact result

theorem materialise_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (f : Fin n→Fin n→BitWork (Wire q))
    (B : Nat) (bound : ∀i j,(f i j).bitOperations≤B) :
    (materialise H large dim room f).bitOperations≤2*n*n*B+(16*n*n+46*n+22)*fee q := by
  let rows:=buildRows large dim f n (Nat.le_refl _) H (zeroWord q) (show H.next+2*n<2^q by omega)
  have source:=build_rows_cost large dim f B bound n (Nat.le_refl _) H (zeroWord q) (show H.next+2*n<2^q by omega)
  have cb : ∀i : Fin n,(atRow rows.heap large rows.value i.val).bitOperations≤8*(n+1)*fee q:=by
    intro i;rw [at_row_cost]
    exact Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 8 (by have h:=i.isLt;omega))
  have outer:=make_outer_cost rows.heap dim (show rows.heap.next+1<2^q by dsimp only [rows];rw [build_rows_next];omega)
    (fun i=>atRow rows.heap large rows.value i.val) (8*(n+1)*fee q) cb
  have result:=matrix_cost_combine n B (fee q) rows.bitOperations
    (makeOuter rows.heap dim (show rows.heap.next+1<2^q by dsimp only [rows];rw [build_rows_next];omega)
      (fun i=>atRow rows.heap large rows.value i.val)).bitOperations source outer
  rw [materialise.eq_def]
  dsimp only
  exact result

end MatrixStore
end Ohlc
