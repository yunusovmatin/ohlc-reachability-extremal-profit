import RankedStore.ActualClosure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

theorem reference_process_append {n : Nat} (q : Nat) (A : Dense n) (pre post : List (Fin n)) (D : Dense n) :
    (NumericalBit.process q A (pre++post) D).value=
      (NumericalBit.process q A post (NumericalBit.process q A pre D).value).value := by
  induction pre generalizing D with
  | nil=>rfl
  | cons k ks ih=>simpa only [List.cons_append,NumericalBit.process] using ih (NumericalBit.fill q A D k).value

theorem reference_prefix_bound {n M : Nat} (q : Nat) (A D : Dense n)
    (ha : MatrixBound M A) (hd : MatrixBound 0 D) (pre : List (Fin n)) :
    MatrixBound (pre.length*M) (NumericalBit.process q A pre D).value := by
  have h:=Bit.process_bounded A D ha hd pre
  rw [←NumericalBit.process_value q A pre D] at h
  simpa only [Nat.zero_add] using h

theorem prefix_next_value {n : Nat} (q : Nat) (A D : Dense n) (pre : List (Fin n)) (k : Fin n) :
    (NumericalBit.process q A (pre++[k]) D).value=
      (NumericalBit.fill q A (NumericalBit.process q A pre D).value k).value := by
  rw [reference_process_append]
  rfl

theorem process_rank_buffer_preserved {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (a : Word q) (M : Nat)
    (m r : Nat) (H : Heap q) (d ptr : Word q) (av : MatrixValid H a dim M) (dv : MatrixValid H d dim r)
    (source : Valid H large dim ptr m) (room : H.next+m*fillStride n<2^q) (data : r+(m+1)*M<2^q)
    (labels : Word q) (values : List Nat) (space : values.length+2<2^q) (rep : RankRep H labels values space 4) :
    RankRep (processCore large dim a M m r H d ptr av dv source room data).result.heap labels values space 4 :=
  StoredPreparation.rank_rep_extension (processCore large dim a M m r H d ptr av dv source room data).extended labels values space 4 rep

end RankedStore
end Ohlc
