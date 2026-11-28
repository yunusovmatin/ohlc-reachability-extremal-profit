import OperationalBridge.Buffers

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace PreparationBridge
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- A preparation readout copies n row references into a preallocated outer
    segment. Every weight payload stays in its existing immutable row. -/
def copyOuter {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) : Action q (Word q) :=
  makeOuter H dim room (fun i=>readWord H p (payloadOffset dim i))

theorem copy_outer_pointer {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) (i : Fin n) :
    rowPointer (copyOuter H p dim room).heap (copyOuter H p dim room).value dim i=
      rowPointer H p dim i := by
  dsimp only [copyOuter,rowPointer,makeOuter,payloadOffset]
  rw [allocate_payload]
  rfl

theorem copy_outer_extension {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) : Extension H (copyOuter H p dim room).heap :=
  allocate_extension H _ _ _ room _

theorem copy_outer_rep {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) (D : Dense n) (rep : MatrixRep H p dim D) :
    MatrixRep (copyOuter H p dim room).heap (copyOuter H p dim room).value dim D :=
  make_outer_rep _ _ _ _ _ (fun i=>rep.rows i)

theorem copy_outer_readout {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) (D : Dense n) (rep : MatrixRep H p dim D) :
    matrixValue (copyOuter H p dim room).heap (copyOuter H p dim room).value dim=
      (Preparation1A.readMatrix H p dim).value := by
  rw [matrix_rep_value _ _ _ _ (copy_outer_rep H p dim room D rep),
    Preparation1A.read_matrix_value H p dim D rep]

theorem copy_outer_cost {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) :
    (copyOuter H p dim room).bitOperations≤(3*n+5)*fee q := by
  have bound:=make_outer_cost H dim room (fun i=>readWord H p (payloadOffset dim i)) (fee q)
    (fun _=>Nat.le_refl _)
  dsimp only [copyOuter]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q)] at bound ⊢
  omega

theorem copy_outer_words {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) :
    (copyOuter H p dim room).heap.allocatedWords=H.allocatedWords+n+2 :=
  make_outer_words _ _ _ _

theorem copy_outer_next {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) :
    (copyOuter H p dim room).heap.next=H.next+1 :=
  allocate_next H _ _ _ room _

theorem copy_outer_sharing {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) (D : Dense n) (rep : MatrixRep H p dim D) (i j : Fin n)
    (same : rowPointer H p dim i=rowPointer H p dim j) :
    rowPointer (copyOuter H p dim room).heap (copyOuter H p dim room).value dim i=
      rowPointer (copyOuter H p dim room).heap (copyOuter H p dim room).value dim j ∧
    RowRep (copyOuter H p dim room).heap (rowPointer H p dim i) dim (fun k=>entries D i k) := by
  refine ⟨by rw [copy_outer_pointer,copy_outer_pointer,same],?_⟩
  exact row_rep_extension (copy_outer_extension H p dim room) _ dim _ (rep.rows i)

theorem copy_outer_addresses {q n : Nat} (H : Heap q) (p : Word q) (dim : Dimension q n)
    (room : H.next+1<2^q) (D : Dense n) (rep : MatrixRep H p dim D) :
    (copyOuter H p dim room).value.val<(copyOuter H p dim room).heap.next ∧
    (∀i : Fin n,(rowPointer (copyOuter H p dim room).heap
      (copyOuter H p dim room).value dim i).val<(copyOuter H p dim room).heap.next) := by
  have r:=copy_outer_rep H p dim room D rep
  exact ⟨r.live,fun i=>(r.rows i).live⟩

end PreparationBridge
end Ohlc
