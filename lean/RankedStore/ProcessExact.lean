import RankedStore.Process

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

theorem process_join_rep {q n M r : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (step : Action q (Word q)) (stepExt : Extension H step.heap)
    (stepNext : step.heap.next=H.next+fillStride n)
    (stepWords : step.heap.allocatedWords=H.allocatedWords+fillFootprint n)
    (stepCost : step.bitOperations≤200*(n+1)^2*fee q)
    (tail : ProcessResult step.heap large dim m M (r+M))
    (readCost : Nat) (readCharge : readCost=10*fee q) (D : Dense n)
    (rep : MatrixRep tail.result.heap tail.result.value dim D) :
    MatrixRep (processJoin H large dim m step stepExt stepNext stepWords stepCost tail readCost readCharge).result.heap
      (processJoin H large dim m step stepExt stepNext stepWords stepCost tail readCost readCharge).result.value dim D := by
  rw [process_join_result]
  exact rep

attribute [local irreducible] processCore processEmpty processJoin fill readIndex

theorem process_core_exact {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (a : Word q) (M : Nat)
    (m r : Nat) (H : Heap q) (d ptr : Word q) (av : MatrixValid H a dim M) (dv : MatrixValid H d dim r)
    (source : Valid H large dim ptr m) (room : H.next+m*fillStride n<2^q) (data : r+(m+1)*M<2^q)
    (A D : Dense n) (ar : MatrixRep H a dim A) (dr : MatrixRep H d dim D)
    (xs : List (Fin n)) (len : xs.length=m) (rep : IndexRep H large dim ptr xs) :
    MatrixRep (processCore large dim a M m r H d ptr av dv source room data).result.heap
      (processCore large dim a M m r H d ptr av dv source room data).result.value dim
      (NumericalBit.process q A xs D).value := by
  induction m generalizing r H d ptr A D xs with
  | zero=>
    have nil : xs=[]:=List.eq_nil_iff_length_eq_zero.mpr len
    subst xs
    rw [processCore]
    unfold processEmpty
    exact dr
  | succ m ih=>
    cases xs with
    | nil=>simp only [List.length_nil] at len;omega
    | cons k ks=>
      let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
      let fits:=matrix_valid_fill_fits H a d dim av dv
        (show r+M<2^q by have h:=process_first_margin r m M;change r+(m+2)*M<2^q at data;omega) head.value.1
      let step:=fill H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
      have ext:=fill_extension H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
      let tailRoom : step.heap.next+m*fillStride n<2^q:=by
        have next:=fill_step_next H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room)
        change step.heap.next=H.next+fillStride n at next
        rw [next]
        simp only [Nat.add_mul,Nat.one_mul] at room
        omega
      let tailData : (r+M)+(m+1)*M<2^q:=by rw [process_margin_step];exact data
      let nextA:=matrix_valid_extension ext a dim av
      let nextD:=matrix_valid_fill H large a d dim av dv head.value.1 fits (process_head_room n m H.next (2^q) room)
      let nextSource:=valid_index_extension ext large dim head.value.2 (valid_tail H large dim ptr source)
      let tail:=processCore large dim a M m (r+M) step.heap step.value head.value.2 nextA nextD nextSource tailRoom tailData
      obtain ⟨next,node,rest⟩:=index_cons H large dim ptr k ks rep
      have eq:=read_index_exact H large dim ptr next k ks (valid_nonempty H large dim ptr source) node
      change head.value=(k,next) at eq
      have oldTail : IndexRep H large dim head.value.2 ks:=by rw [eq];exact rest
      have nextRep:=index_extension ext large dim head.value.2 ks oldTail
      have newA:=matrix_rep_extension ext a dim A ar
      have newD:=fill_rep H large a d dim head.value.1 fits (process_head_room n m H.next (2^q) room) A D ar dr
      have result:=ih (r+M) step.heap step.value head.value.2 nextA nextD nextSource tailRoom tailData
        A (NumericalBit.fill q A D head.value.1).value newA newD ks
        (by simp only [List.length_cons] at len;omega) nextRep
      have listEq : (NumericalBit.process q A (k::ks) D).value=
          (NumericalBit.process q A ks (NumericalBit.fill q A D head.value.1).value).value:=by rw [eq];rfl
      rw [listEq,processCore]
      change MatrixRep (processJoin H large dim m step ext _ _ _ tail head.bitOperations _).result.heap
        (processJoin H large dim m step ext _ _ _ tail head.bitOperations _).result.value dim _
      rw [process_join_result]
      exact result

end RankedStore
end Ohlc
