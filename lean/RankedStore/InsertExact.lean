import RankedStore.Insert

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

theorem insert_empty_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (x : Fin n) (ptr : Word q) (source : Valid H large dim ptr 0) (room : H.next+1<2^q)
    (xs : List (Fin n)) (rep : IndexRep H large dim ptr xs) :
    IndexRep (insertEmpty H large dim x ptr source room).result.heap large dim
      (insertEmpty H large dim x ptr source room).result.value (x::xs) :=
  put_index_rep H large dim x ptr room xs rep

theorem insert_before_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (x : Fin n) (ptr : Word q) (m : Nat) (source : Valid H large dim ptr (m+1))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q)
    (xs : List (Fin n)) (rep : IndexRep H large dim ptr xs) :
    IndexRep (insertBefore H large dim x ptr m source room readCost testCost readCharge testCharge).result.heap large dim
      (insertBefore H large dim x ptr m source room readCost testCost readCharge testCharge).result.value (x::xs) := by
  rw [before_result]
  dsimp only
  exact put_index_rep H large dim x ptr (by omega) xs rep

theorem insert_after_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (head : Fin n) (m : Nat) (sub : IndexResult H large dim (m+1) (m+1) (64*(m+1)))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q)
    (xs : List (Fin n)) (rep : IndexRep sub.result.heap large dim sub.result.value xs) :
    IndexRep (insertAfter H large dim head m sub room readCost testCost readCharge testCharge).result.heap large dim
      (insertAfter H large dim head m sub room readCost testCost readCharge testCharge).result.value (head::xs) := by
  rw [after_result]
  dsimp only
  exact put_index_rep sub.result.heap large dim head sub.result.value (by have h:=sub.next_le;omega) xs rep

attribute [local irreducible] insertCore insertEmpty insertBefore insertAfter readIndex rankLe

theorem insert_core_exact {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (labels : Word q) (x : Fin n)
    (m : Nat) (H : Heap q) (ptr : Word q) (source : Valid H large dim ptr m) (room : H.next+m+1<2^q)
    (xs : List (Fin n)) (len : xs.length=m) (rep : IndexRep H large dim ptr xs) :
    IndexRep (insertCore large dim labels x m H ptr source room).result.heap large dim
      (insertCore large dim labels x m H ptr source room).result.value
      (NumericalBit.insert q (labelView H labels dim) x xs).value := by
  induction m generalizing H ptr xs with
  | zero=>
    have nil : xs=[]:=List.eq_nil_iff_length_eq_zero.mpr len
    subst xs
    rw [insertCore]
    exact insert_empty_rep H large dim x ptr source (by omega) [] rep
  | succ m ih=>
    cases xs with
    | nil=>simp only [List.length_nil] at len;omega
    | cons y ys=>
      let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
      let test:=rankLe H labels dim x head.value.1
      obtain ⟨tail,node,rest⟩:=index_cons H large dim ptr y ys rep
      have eq:=read_index_exact H large dim ptr tail y ys (valid_nonempty H large dim ptr source) node
      change head.value=(y,tail) at eq
      by_cases yes : test.value=true
      · have decision : (rankLe H labels dim x y).value=true:=by
          change (rankLe H labels dim x head.value.1).value=true at yes
          rw [eq] at yes;exact yes
        rw [reference_insert_true H labels dim x y ys decision,insertCore]
        rw [if_pos yes]
        exact insert_before_rep H large dim x ptr m source (by omega) head.bitOperations test.bitOperations
          (read_index_cost H large dim ptr _) (rank_le_cost H large labels dim x head.value.1) (y::ys) rep
      · have no : test.value=false:=by
          cases h : test.value with
          | false=>rfl
          | true=>exact False.elim (yes h)
        have decision : (rankLe H labels dim x y).value=false:=by
          change (rankLe H labels dim x head.value.1).value=false at no
          rw [eq] at no;exact no
        have tailRep : IndexRep H large dim head.value.2 ys:=by rw [eq];exact rest
        let sub:=insertCore large dim labels x m H head.value.2 (valid_tail H large dim ptr source) (show H.next+m+1<2^q by omega)
        have subRep:=ih H head.value.2 (valid_tail H large dim ptr source) (show H.next+m+1<2^q by omega)
          ys (by simp only [List.length_cons] at len;omega) tailRep
        have listEq : (NumericalBit.insert q (labelView H labels dim) x (y::ys)).value=
            head.value.1::(NumericalBit.insert q (labelView H labels dim) x ys).value:=by
          rw [eq,reference_insert_false H labels dim x y ys decision]
        rw [listEq,insertCore]
        rw [if_neg yes]
        exact insert_after_rep H large dim head.value.1 m sub (by omega) head.bitOperations test.bitOperations
          (read_index_cost H large dim ptr _) (rank_le_cost H large labels dim x head.value.1) _ subRep

end RankedStore
end Ohlc
