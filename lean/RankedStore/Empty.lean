import RankedStore.ProcessExact

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def emptyMatrix {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : Action q (Word q):=
  materialise H large dim room (fun _ _=>⟨infinityWire q,fee q⟩)

theorem empty_matrix_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) :
    MatrixRep (emptyMatrix H large dim room).heap (emptyMatrix H large dim room).value dim (NumericalBit.empty q n).value := by
  have rep:=materialise_rep H large dim room (fun _ _=>(⟨infinityWire q,fee q⟩ : BitWork (Wire q)))
  simpa only [decode_infinity,NumericalBit.empty_value,empty_work_value] using rep

theorem empty_matrix_valid {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) :
    MatrixValid (emptyMatrix H large dim room).heap (emptyMatrix H large dim room).value dim 0 :=
  ⟨(NumericalBit.empty q n).value,empty_matrix_rep H large dim room,
    by rw [NumericalBit.empty_value];exact empty_bounded n 0⟩

theorem empty_matrix_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : Extension H (emptyMatrix H large dim room).heap:=materialise_extension H large dim room _

theorem empty_matrix_next {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : (emptyMatrix H large dim room).heap.next=H.next+2*n+1:=materialise_next H large dim room _

theorem empty_matrix_words {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) :
    (emptyMatrix H large dim room).heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2:=materialise_words H large dim room _

theorem empty_charge_algebra (n F C : Nat) (h : C≤2*n*n*F+(16*n*n+46*n+22)*F) :
    C≤100*(n+1)^2*F := by grind

theorem empty_matrix_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : (emptyMatrix H large dim room).bitOperations≤100*(n+1)^2*fee q := by
  have h:=materialise_cost H large dim room (fun _ _=>(⟨infinityWire q,fee q⟩ : BitWork (Wire q))) (fee q) (fun _ _=>Nat.le_refl _)
  exact empty_charge_algebra n (fee q) _ h

def closureNodes (n : Nat) : Nat:=(n+n^2)+(2*n+1)+n*fillStride n

def closureFootprint (n : Nat) : Nat:=4*(n+n^2)+(n*(2*n+6)+n+2)+n*fillFootprint n

theorem closure_first_room (n cursor cap : Nat) (room : cursor+closureNodes n<cap) : cursor+n+n^2<cap := by
  dsimp only [closureNodes] at room
  omega

theorem closure_initial_room (n cursor afterSort cap : Nat) (sorted : afterSort≤cursor+(n+n^2))
    (room : cursor+closureNodes n<cap) : afterSort+2*n+1<cap := by
  dsimp only [closureNodes] at room
  omega

theorem closure_process_room (n cursor afterSort afterInit cap : Nat)
    (sorted : afterSort≤cursor+(n+n^2)) (init : afterInit=afterSort+2*n+1)
    (room : cursor+closureNodes n<cap) : afterInit+n*fillStride n<cap := by
  dsimp only [closureNodes] at room
  omega

theorem closure_charge_algebra (n F S E P : Nat)
    (s : S≤320*(n+1)^2*F) (e : E≤100*(n+1)^2*F) (p : P≤256*(n+1)*(n+1)^2*F) :
    S+E+P+32*F≤1024*(n+1)^3*F := by grind

structure ClosureResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (M : Nat) where
  result : Action q (Word q)
  extended : Extension H result.heap
  next_le : result.heap.next≤H.next+closureNodes n
  words_le : result.heap.allocatedWords≤H.allocatedWords+closureFootprint n
  bounded : MatrixValid result.heap result.value dim (n*M)
  charged : result.bitOperations≤1024*(n+1)^3*fee q

end RankedStore
end Ohlc
