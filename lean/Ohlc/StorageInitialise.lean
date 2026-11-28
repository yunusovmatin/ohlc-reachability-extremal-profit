import Ohlc.StorageRows

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

structure Matrices (q : Nat) where
  zero : Word q
  one : Word q
  deriving DecidableEq

structure PairRep {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n) (D : Scatter.Matrices n) : Prop where
  zero : MatrixRep H p.zero dim D.zero
  one : MatrixRep H p.one dim D.one

def initialise {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) : Action q (Matrices q) :=
  let r := makeRow H dim (by omega) (fun _ => ⟨infinityWire q,fee q⟩)
  let z := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (fun _ => ⟨r.value,fee q⟩)
  let u := makeOuter z.heap dim (by dsimp only [z,r,makeOuter,makeRow]; rw [allocate_next,allocate_next]; omega)
    (fun _ => ⟨r.value,fee q⟩)
  ⟨⟨z.value,u.value⟩,u.heap,r.bitOperations+z.bitOperations+u.bitOperations+6*fee q⟩

theorem initialise_next {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (initialise H dim room).heap.next=H.next+3 := by
  dsimp only [initialise,makeOuter,makeRow]
  rw [allocate_next,allocate_next,allocate_next]

theorem initialise_words {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (initialise H dim room).heap.allocatedWords=H.allocatedWords+4*n+6 := by
  dsimp only [initialise]
  rw [make_outer_words,make_outer_words,make_row_words]
  omega

theorem initialise_extension {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    Extension H (initialise H dim room).heap := by
  dsimp only [initialise,makeRow,makeOuter]
  exact extension_trans (extension_trans (allocate_extension _ _ _ _ _ _) (allocate_extension _ _ _ _ _ _))
    (allocate_extension _ _ _ _ _ _)

theorem initialise_cost {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (initialise H dim room).bitOperations≤(20*n+30)*fee q := by
  let r := makeRow H dim (show H.next+1<2^q by omega) (fun _ => ⟨infinityWire q,fee q⟩)
  let z := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (fun _ => ⟨r.value,fee q⟩)
  let u := makeOuter z.heap dim (by dsimp only [z,r,makeOuter,makeRow]; rw [allocate_next,allocate_next]; omega)
    (fun _ => ⟨r.value,fee q⟩)
  have rc : r.bitOperations≤(2*n)*(fee q+4*fee q)+5*fee q := make_row_cost H dim _ _ (fee q) (fun _ => Nat.le_refl _)
  have zc : z.bitOperations≤n*(fee q+2*fee q)+5*fee q := make_outer_cost r.heap dim _ _ (fee q) (fun _ => Nat.le_refl _)
  have uc : u.bitOperations≤n*(fee q+2*fee q)+5*fee q := make_outer_cost z.heap dim _ _ (fee q) (fun _ => Nat.le_refl _)
  change r.bitOperations+z.bitOperations+u.bitOperations+6*fee q≤(20*n+30)*fee q
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q),Nat.mul_left_comm n 4 (fee q)] at rc zc uc ⊢
  omega

theorem initialise_rep {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    PairRep (initialise H dim room).heap (initialise H dim room).value dim (Scatter.empty n) := by
  let r := makeRow H dim (show H.next+1<2^q by omega) (fun _ => ⟨infinityWire q,fee q⟩)
  let z := makeOuter r.heap dim (by dsimp only [r,makeRow]; rw [allocate_next]; omega) (fun _ => ⟨r.value,fee q⟩)
  let u := makeOuter z.heap dim (by dsimp only [z,r,makeOuter,makeRow]; rw [allocate_next,allocate_next]; omega)
    (fun _ => ⟨r.value,fee q⟩)
  have row : RowRep r.heap r.value dim (fun _ => Weight.infinity) := make_row_rep H dim _ _
  have zr : MatrixRep z.heap z.value dim (Scatter.empty n).zero :=
    make_outer_rep r.heap dim _ _ _ (by intro i; simpa only [Scatter.empty,entries_tabulate] using row)
  have rowAfterZ : RowRep z.heap r.value dim (fun _ => Weight.infinity) :=
    row_rep_extension (allocate_extension _ _ _ _ _ _) _ dim _ row
  have ur : MatrixRep u.heap u.value dim (Scatter.empty n).one :=
    make_outer_rep z.heap dim _ _ _ (by intro i; simpa only [Scatter.empty,entries_tabulate] using rowAfterZ)
  have zrFinal : MatrixRep u.heap z.value dim (Scatter.empty n).zero := matrix_rep_extension (allocate_extension _ _ _ _ _ _) _ dim _ zr
  exact ⟨zrFinal,ur⟩

theorem initialise_value {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) :
    matrixValue (initialise H dim room).heap (initialise H dim room).value.zero dim=(Scatter.empty n).zero ∧
    matrixValue (initialise H dim room).heap (initialise H dim room).value.one dim=(Scatter.empty n).one :=
  ⟨matrix_rep_value _ _ _ _ (initialise_rep H dim room).zero,
    matrix_rep_value _ _ _ _ (initialise_rep H dim room).one⟩

end Storage
end Ohlc
