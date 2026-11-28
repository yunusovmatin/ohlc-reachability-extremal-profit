import RankedStore.ProcessState

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore
attribute [local irreducible] fill readIndex processEmpty processJoin

def processCore {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (a : Word q) (M : Nat) :
    (m r : Nat)→(H : Heap q)→(d ptr : Word q)→MatrixValid H a dim M→MatrixValid H d dim r→
    Valid H large dim ptr m→H.next+m*fillStride n<2^q→r+(m+1)*M<2^q→ProcessResult H large dim m M r
  | 0,r,H,d,_,_,dv,_,_,_=>processEmpty H large dim d dv
  | m+1,r,H,d,ptr,av,dv,source,room,data=>
    let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
    let fits:=matrix_valid_fill_fits H a d dim av dv (by
      have h:=process_first_margin r m M;change r+(m+2)*M<2^q at data;omega) head.value.1
    let step:=fill H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
    let ext:=fill_extension H large a d dim head.value.1 fits _
    let tail:=processCore large dim a M m (r+M) step.heap step.value head.value.2
      (matrix_valid_extension ext a dim av) (matrix_valid_fill H large a d dim av dv head.value.1 fits _)
      (valid_index_extension ext large dim head.value.2 (valid_tail H large dim ptr source))
      (by
        have next:=fill_step_next H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
        change step.heap.next=H.next+fillStride n at next
        rw [next]
        simp only [Nat.add_mul,Nat.one_mul] at room
        omega)
      (by rw [process_margin_step];exact data)
    processJoin H large dim m step ext (fill_step_next H large a d dim head.value.1 fits _)
      (fill_step_words H large a d dim head.value.1 fits _) (fill_cost H large a d dim head.value.1 fits _)
      tail head.bitOperations (read_index_cost H large dim ptr _)

end RankedStore
end Ohlc
