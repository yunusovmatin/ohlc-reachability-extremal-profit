import RankedStore.Empty

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def finishClosure {q n M : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (sorted : IndexResult H large dim n (n+n^2) (320*(n+1)^2))
    (initial : Action q (Word q)) (iext : Extension sorted.result.heap initial.heap)
    (inext : initial.heap.next=sorted.result.heap.next+2*n+1)
    (iwords : initial.heap.allocatedWords=sorted.result.heap.allocatedWords+n*(2*n+6)+n+2)
    (icost : initial.bitOperations≤100*(n+1)^2*fee q)
    (proc : ProcessResult initial.heap large dim n M 0) : ClosureResult H large dim M := by
  let result : Action q (Word q):=⟨proc.result.value,proc.result.heap,
    sorted.result.bitOperations+initial.bitOperations+proc.result.bitOperations+32*fee q⟩
  refine ⟨result,extension_trans (extension_trans sorted.extended iext) proc.extended,?_,?_,?_,?_⟩
  · have old:=sorted.next_le
    have next:=proc.next_eq
    change proc.result.heap.next≤H.next+closureNodes n
    dsimp only [closureNodes]
    omega
  · have old:=sorted.words_le
    have next:=proc.words_eq
    change proc.result.heap.allocatedWords≤H.allocatedWords+closureFootprint n
    dsimp only [closureFootprint]
    omega
  · simpa only [Nat.zero_add] using proc.bounded
  · exact closure_charge_algebra n (fee q) sorted.result.bitOperations initial.bitOperations proc.result.bitOperations
      sorted.charged icost proc.charged

theorem finish_closure_result {q n M : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (sorted : IndexResult H large dim n (n+n^2) (320*(n+1)^2))
    (initial : Action q (Word q)) (iext : Extension sorted.result.heap initial.heap)
    (inext : initial.heap.next=sorted.result.heap.next+2*n+1)
    (iwords : initial.heap.allocatedWords=sorted.result.heap.allocatedWords+n*(2*n+6)+n+2)
    (icost : initial.bitOperations≤100*(n+1)^2*fee q)
    (proc : ProcessResult initial.heap large dim n M 0) :
    (finishClosure H large dim sorted initial iext inext iwords icost proc).result=
      ⟨proc.result.value,proc.result.heap,sorted.result.bitOperations+initial.bitOperations+proc.result.bitOperations+32*fee q⟩:=rfl

attribute [local irreducible] order emptyMatrix processCore finishClosure

def closureCore {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a labels : Word q) (M : Nat) (av : MatrixValid H a dim M)
    (room : H.next+closureNodes n<2^q) (data : (n+1)*M<2^q) : ClosureResult H large dim M :=
  let sorted:=order H large dim labels (closure_first_room n H.next (2^q) room)
  let initial:=emptyMatrix sorted.result.heap large dim
    (closure_initial_room n H.next sorted.result.heap.next (2^q) sorted.next_le room)
  let iext:=empty_matrix_extension sorted.result.heap large dim _
  let sourceExt:=extension_trans sorted.extended iext
  let proc:=processCore large dim a M n 0 initial.heap initial.value sorted.result.value
    (matrix_valid_extension sourceExt a dim av) (empty_matrix_valid sorted.result.heap large dim _)
    (valid_index_extension iext large dim sorted.result.value sorted.valid)
    (closure_process_room n H.next sorted.result.heap.next initial.heap.next (2^q) sorted.next_le
      (empty_matrix_next sorted.result.heap large dim _) room)
    (by simpa only [Nat.zero_add] using data)
  finishClosure H large dim sorted initial iext (empty_matrix_next sorted.result.heap large dim _)
    (empty_matrix_words sorted.result.heap large dim _) (empty_matrix_cost sorted.result.heap large dim _) proc

theorem closure_core_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a labels : Word q) (M : Nat) (av : MatrixValid H a dim M)
    (room : H.next+closureNodes n<2^q) (data : (n+1)*M<2^q) (live : labels.val<H.next)
    (A : Dense n) (ar : MatrixRep H a dim A) :
    MatrixRep (closureCore H large dim a labels M av room data).result.heap
      (closureCore H large dim a labels M av room data).result.value dim
      (NumericalBit.closure q A (labelView H labels dim)).value := by
  let sorted:=order H large dim labels (closure_first_room n H.next (2^q) room)
  let initialRoom:=closure_initial_room n H.next sorted.result.heap.next (2^q) sorted.next_le room
  let initial:=emptyMatrix sorted.result.heap large dim initialRoom
  have iext:=empty_matrix_extension sorted.result.heap large dim initialRoom
  have sourceExt:=extension_trans sorted.extended iext
  let av0:=matrix_valid_extension sourceExt a dim av
  let dv0:=empty_matrix_valid sorted.result.heap large dim initialRoom
  let source:=valid_index_extension iext large dim sorted.result.value sorted.valid
  let procRoom:=closure_process_room n H.next sorted.result.heap.next initial.heap.next (2^q) sorted.next_le
    (empty_matrix_next sorted.result.heap large dim initialRoom) room
  let procData : 0+(n+1)*M<2^q:=by simpa only [Nat.zero_add] using data
  let proc:=processCore large dim a M n 0 initial.heap initial.value sorted.result.value av0 dv0 source procRoom procData
  have sr:=order_exact H large dim labels (closure_first_room n H.next (2^q) room) live
  have initialSeq:=index_extension iext large dim sorted.result.value _ sr
  have initialA:=matrix_rep_extension sourceExt a dim A ar
  have initialD:=empty_matrix_rep sorted.result.heap large dim initialRoom
  have sem:=process_core_exact large dim a M n 0 initial.heap initial.value sorted.result.value av0 dv0 source procRoom procData
    A (NumericalBit.empty q n).value initialA initialD
    (NumericalBit.sort q (labelView H labels dim) (NumericalBit.indices q n).value).value
    (by rw [NumericalBit.sort_length,NumericalBit.indices_length]) initialSeq
  rw [closureCore,finish_closure_result]
  change MatrixRep proc.result.heap proc.result.value dim (NumericalBit.closure q A (labelView H labels dim)).value
  exact sem

end RankedStore
end Ohlc
