import RankedStore.ExecExact
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def ClosureSafe {q n : Nat} (H : Heap q) (a : Word q) (dim : Dimension q n) : Prop :=
  ∃M,MatrixValid H a dim M ∧ (n+1)*M<2^q

theorem initial_process_safe {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a : Word q) (safe : ClosureSafe H a dim)
    (sorted : IndexResult H large dim n (n+n^2) (320*(n+1)^2))
    (room : sorted.result.heap.next+2*n+1<2^q) :
    ProcessSafe (emptyMatrix sorted.result.heap large dim room).heap a
      (emptyMatrix sorted.result.heap large dim room).value dim n := by
  obtain ⟨M,av,data⟩:=safe
  exact ⟨M,0,matrix_valid_extension (extension_trans sorted.extended
    (empty_matrix_extension sorted.result.heap large dim room)) a dim av,
    empty_matrix_valid sorted.result.heap large dim room,by simpa only [Nat.zero_add] using data⟩

attribute [local irreducible] order emptyMatrix processExec processCore finishClosure

def closureExec {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a labels : Word q) (room : H.next+closureNodes n<2^q) (safe : ClosureSafe H a dim) : Action q (Word q) :=
  let sorted:=order H large dim labels (closure_first_room n H.next (2^q) room)
  let initialRoom:=closure_initial_room n H.next sorted.result.heap.next (2^q) sorted.next_le room
  let initial:=emptyMatrix sorted.result.heap large dim initialRoom
  let iext:=empty_matrix_extension sorted.result.heap large dim initialRoom
  let proc:=processExec large dim a n initial.heap initial.value sorted.result.value
    (valid_index_extension iext large dim sorted.result.value sorted.valid)
    (closure_process_room n H.next sorted.result.heap.next initial.heap.next (2^q) sorted.next_le
      (empty_matrix_next sorted.result.heap large dim _) room)
    (initial_process_safe H large dim a safe sorted initialRoom)
  ⟨proc.result.value,proc.result.heap,
    sorted.result.bitOperations+initial.bitOperations+proc.result.bitOperations+32*fee q⟩

theorem closure_exec_eq {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a labels : Word q) (M : Nat) (av : MatrixValid H a dim M)
    (room : H.next+closureNodes n<2^q) (data : (n+1)*M<2^q) (safe : ClosureSafe H a dim) :
    closureExec H large dim a labels room safe=(closureCore H large dim a labels M av room data).result := by
  rw [closureExec,closureCore,finish_closure_result]
  apply congrArg (fun tail : Action q (Word q) =>
    Action.mk tail.value tail.heap
      ((order H large dim labels (closure_first_room n H.next (2^q) room)).result.bitOperations+
       (emptyMatrix (order H large dim labels (closure_first_room n H.next (2^q) room)).result.heap large dim
         (closure_initial_room n H.next _ (2^q)
           (order H large dim labels (closure_first_room n H.next (2^q) room)).next_le room)).bitOperations+
       tail.bitOperations+32*fee q))
  exact process_exec_eq large dim a M n 0 _ _ _ _ _ _ _ _ _
end Ohlc.RankedStore
