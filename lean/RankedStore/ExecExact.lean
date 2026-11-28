import RankedStore.ExecProcess
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore
attribute [local irreducible] fill readIndex execEmpty execJoin processEmpty processJoin

theorem process_exec_eq {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (a : Word q) (M : Nat)
    (m r : Nat) (H : Heap q) (d ptr : Word q)
    (av : MatrixValid H a dim M) (dv : MatrixValid H d dim r)
    (source : Valid H large dim ptr m) (room : H.next+m*fillStride n<2^q)
    (data : r+(m+1)*M<2^q) (safe : ProcessSafe H a d dim m) :
    (processExec large dim a m H d ptr source room safe).result=
    (processCore large dim a M m r H d ptr av dv source room data).result := by
  induction m generalizing r H d ptr with
  | zero => unfold processExec processCore execEmpty processEmpty;rfl
  | succ m ih =>
    rw [processExec,processCore,exec_join_result,process_join_result]
    apply congrArg (fun tail : Action q (Word q) =>
      Action.mk tail.value tail.heap
        ((readIndex H large dim ptr (valid_nonempty H large dim ptr source)).bitOperations+
         (fill H large a d dim
           (readIndex H large dim ptr (valid_nonempty H large dim ptr source)).value.1
           (exec_fill_fits H a d dim safe _) (process_head_room n m H.next (2^q) room)).bitOperations+
         tail.bitOperations+12*fee q))
    exact ih (r+M) _ _ _ _ _ _ _ _ _
end Ohlc.RankedStore
