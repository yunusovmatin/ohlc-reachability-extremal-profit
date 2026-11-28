import RankedStore.Prefix

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

/-- Bound witnesses are contained in Prop and cannot supply runtime values. -/
def ProcessSafe {q n : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n) (m : Nat) : Prop:=
  ∃M r,MatrixValid H a dim M ∧ MatrixValid H d dim r ∧ r+(m+1)*M<2^q

theorem exec_fill_fits {q n m : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n)
    (safe : ProcessSafe H a d dim (m+1)) (k : Fin n) : ∀i,Fits q (column H a d dim k i).value := by
  obtain ⟨M,r,av,dv,data⟩:=safe
  exact matrix_valid_fill_fits H a d dim av dv (by have h:=process_first_margin r m M;change r+(m+2)*M<2^q at data;omega) k

theorem exec_tail_safe {q n m : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n)
    (safe : ProcessSafe H a d dim (m+1)) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    ProcessSafe (fill H large a d dim k fits room).heap a (fill H large a d dim k fits room).value dim m := by
  obtain ⟨M,r,av,dv,data⟩:=safe
  exact ⟨M,r+M,matrix_valid_extension (fill_extension H large a d dim k fits room) a dim av,
    matrix_valid_fill H large a d dim av dv k fits room,by rw [process_margin_step];exact data⟩

structure ExecProcessResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat) where
  result : Action q (Word q)
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+m*fillStride n
  words_eq : result.heap.allocatedWords=H.allocatedWords+m*fillFootprint n
  charged : result.bitOperations≤256*(m+1)*(n+1)^2*fee q

def execEmpty {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (d : Word q) : ExecProcessResult H large dim 0 :=
  ⟨⟨d,H,fee q⟩,extension_refl H,by change H.next=H.next+0*fillStride n;omega,
    by change H.allocatedWords=H.allocatedWords+0*fillFootprint n;omega,
    by
      change fee q≤256*(0+1)*(n+1)^2*fee q
      have one : 1≤(n+1)^2:=Nat.one_le_pow _ _ (by omega)
      have h:=Nat.mul_le_mul_right (fee q) (show 1≤256*(0+1)*(n+1)^2 by omega)
      simpa only [Nat.one_mul] using h⟩

def execJoin {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (step : Action q (Word q)) (stepExt : Extension H step.heap)
    (stepNext : step.heap.next=H.next+fillStride n)
    (stepWords : step.heap.allocatedWords=H.allocatedWords+fillFootprint n)
    (stepCost : step.bitOperations≤200*(n+1)^2*fee q)
    (tail : ExecProcessResult step.heap large dim m)
    (readCost : Nat) (readCharge : readCost=10*fee q) : ExecProcessResult H large dim (m+1) := by
  let result : Action q (Word q):=⟨tail.result.value,tail.result.heap,
    readCost+step.bitOperations+tail.result.bitOperations+12*fee q⟩
  refine ⟨result,extension_trans stepExt tail.extended,?_,?_,?_⟩
  · change tail.result.heap.next=H.next+(m+1)*fillStride n
    rw [tail.next_eq,stepNext];simp only [Nat.add_mul,Nat.one_mul];omega
  · change tail.result.heap.allocatedWords=H.allocatedWords+(m+1)*fillFootprint n
    rw [tail.words_eq,stepWords];simp only [Nat.add_mul,Nat.one_mul];omega
  · have h:=process_charge_join n m (fee q) step.bitOperations tail.result.bitOperations stepCost tail.charged
    change readCost+step.bitOperations+tail.result.bitOperations+12*fee q≤_
    rw [readCharge];simpa only [Nat.add_assoc] using h

theorem exec_join_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (step : Action q (Word q)) (stepExt : Extension H step.heap)
    (stepNext : step.heap.next=H.next+fillStride n)
    (stepWords : step.heap.allocatedWords=H.allocatedWords+fillFootprint n)
    (stepCost : step.bitOperations≤200*(n+1)^2*fee q)
    (tail : ExecProcessResult step.heap large dim m)
    (readCost : Nat) (readCharge : readCost=10*fee q) :
    (execJoin H large dim m step stepExt stepNext stepWords stepCost tail readCost readCharge).result=
      ⟨tail.result.value,tail.result.heap,readCost+step.bitOperations+tail.result.bitOperations+12*fee q⟩:=rfl

attribute [local irreducible] fill readIndex execEmpty execJoin

def processExec {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (a : Word q) :
    (m : Nat)→(H : Heap q)→(d ptr : Word q)→Valid H large dim ptr m→
    H.next+m*fillStride n<2^q→ProcessSafe H a d dim m→ExecProcessResult H large dim m
  | 0,H,d,_,_,_,_=>execEmpty H large dim d
  | m+1,H,d,ptr,source,room,safe=>
    let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
    let fits:=exec_fill_fits H a d dim safe head.value.1
    let step:=fill H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
    let ext:=fill_extension H large a d dim head.value.1 fits _
    let tail:=processExec large dim a m step.heap step.value head.value.2
      (valid_index_extension ext large dim head.value.2 (valid_tail H large dim ptr source))
      (by
        have next:=fill_step_next H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
        change step.heap.next=H.next+fillStride n at next
        rw [next];simp only [Nat.add_mul,Nat.one_mul] at room;omega)
      (exec_tail_safe H large a d dim safe head.value.1 fits _)
    execJoin H large dim m step ext (fill_step_next H large a d dim head.value.1 fits _)
      (fill_step_words H large a d dim head.value.1 fits _) (fill_cost H large a d dim head.value.1 fits _)
      tail head.bitOperations (read_index_cost H large dim ptr _)

end RankedStore
end Ohlc
