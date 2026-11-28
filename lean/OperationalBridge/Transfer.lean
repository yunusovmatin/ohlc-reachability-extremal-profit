import OperationalBridge.Outer

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace PreparationBridge
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Three preallocated readout buffers. The two matrix buffers contain row
    references, while the rank buffer contains copied scalar words. -/
def transfer {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q) :
    Action q (Storage.Matrices q × Word q) :=
  let z:=copyOuter H refs.zero dim (by omega)
  let u:=copyOuter z.heap refs.one dim (by rw [copy_outer_next]; omega)
  let r:=copyRanks u.heap large rank n (by dsimp [Dimension] at dim; omega)
    (by rw [copy_outer_next,copy_outer_next]; omega)
  ⟨(⟨z.value,u.value⟩,r.value),r.heap,
    z.bitOperations+u.bitOperations+r.bitOperations+16*fee q⟩

theorem transfer_next {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (transfer H large refs rank dim room).heap.next=H.next+3 := by
  dsimp only [transfer,copyRanks,packStoredRanks]
  rw [allocate_next,copy_outer_next,copy_outer_next]

theorem transfer_words {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (transfer H large refs rank dim room).heap.allocatedWords=H.allocatedWords+3*n+6 := by
  dsimp only [transfer,copyRanks,packStoredRanks]
  rw [allocate_words,copy_outer_words,copy_outer_words]
  omega

theorem transfer_extension {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q) :
    Extension H (transfer H large refs rank dim room).heap := by
  let z:=copyOuter H refs.zero dim (show H.next+1<2^q by omega)
  let u:=copyOuter z.heap refs.one dim (by rw [copy_outer_next]; omega)
  have e1:=copy_outer_extension H refs.zero dim (show H.next+1<2^q by omega)
  have e2:=copy_outer_extension z.heap refs.one dim (show z.heap.next+1<2^q by dsimp only [z]; rw [copy_outer_next]; omega)
  have e3 : Extension u.heap (copyRanks u.heap large rank n (by dsimp [Dimension] at dim; omega)
      (by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega)).heap :=
    allocate_extension u.heap _ _ _ (by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega) _
  exact extension_trans (extension_trans e1 e2) e3

theorem transfer_cost {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q) :
    (transfer H large refs rank dim room).bitOperations≤(9*n+31)*fee q := by
  let z:=copyOuter H refs.zero dim (show H.next+1<2^q by omega)
  let u:=copyOuter z.heap refs.one dim (by rw [copy_outer_next]; omega)
  have zc:=copy_outer_cost H refs.zero dim (show H.next+1<2^q by omega)
  have uc:=copy_outer_cost z.heap refs.one dim (show z.heap.next+1<2^q by dsimp only [z]; rw [copy_outer_next]; omega)
  have rc:=copy_ranks_cost u.heap large rank n (show n+2<2^q by dsimp [Dimension] at dim; omega)
    (show u.heap.next+1<2^q by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega)
  change z.bitOperations+u.bitOperations+_+16*fee q≤_
  dsimp only [z,u] at zc uc rc ⊢
  simp only [Nat.add_mul,Nat.mul_assoc] at zc uc rc ⊢
  omega

theorem transfer_rep {q n : Nat} (H : Heap q) (large : 4<2^q) (refs : Storage.Matrices q)
    (rank : Word q) (dim : Dimension q n) (room : H.next+3<2^q)
    (D : Scatter.Matrices n) (matrices : PairRep H refs dim D)
    (xs : List Nat) (len : xs.length=n) (space : xs.length+2<2^q)
    (kind : Nat) (labels : RankRep H rank xs space kind) :
    PairRep (transfer H large refs rank dim room).heap (transfer H large refs rank dim room).value.1 dim D ∧
    RankRep (transfer H large refs rank dim room).heap (transfer H large refs rank dim room).value.2
      xs space 4 := by
  let z:=copyOuter H refs.zero dim (show H.next+1<2^q by omega)
  let u:=copyOuter z.heap refs.one dim (by rw [copy_outer_next]; omega)
  let r:=copyRanks u.heap large rank n (show n+2<2^q by dsimp [Dimension] at dim; omega)
    (by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega)
  have e1:=copy_outer_extension H refs.zero dim (show H.next+1<2^q by omega)
  have e2:=copy_outer_extension z.heap refs.one dim (show z.heap.next+1<2^q by dsimp only [z]; rw [copy_outer_next]; omega)
  have e3 : Extension u.heap r.heap := allocate_extension u.heap _ _ _
    (by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega) _
  have zr:=copy_outer_rep H refs.zero dim (show H.next+1<2^q by omega) D.zero matrices.zero
  have oldU:=matrix_rep_extension e1 refs.one dim D.one matrices.one
  have ur:=copy_outer_rep z.heap refs.one dim (show z.heap.next+1<2^q by dsimp only [z]; rw [copy_outer_next]; omega) D.one oldU
  have lab : RankRep u.heap rank xs space kind := by
    refine ⟨Nat.lt_of_lt_of_le labels.live (extension_trans e1 e2).next,?_,?_,?_⟩
    · rw [(extension_trans e1 e2).frame rank labels.live]; exact labels.tag
    · rw [(extension_trans e1 e2).frame rank labels.live]; exact labels.length
    · intro i; rw [(extension_trans e1 e2).frame rank labels.live]; exact labels.contents i
  constructor
  · exact ⟨matrix_rep_extension (extension_trans e2 e3) z.value dim D.zero zr,
      matrix_rep_extension e3 u.value dim D.one ur⟩
  · have rr:=copy_ranks_rep u.heap large rank xs space (by dsimp only [u,z]; rw [copy_outer_next,copy_outer_next]; omega) kind lab
    simpa only [len] using rr

end PreparationBridge
end Ohlc
