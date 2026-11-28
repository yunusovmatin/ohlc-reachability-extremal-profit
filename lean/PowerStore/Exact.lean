import PowerStore.Core
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore
attribute [local irreducible] productStage powerEmpty finishEven finishOdd identityStored

theorem stage_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a b : Word q)
 (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value)
 (A B : Dense n) (ar : MatrixRep H a dim A) (br : MatrixRep H b dim B) :
 MatrixRep (productStage H large dim a b room fits).result.heap
 (productStage H large dim a b room fits).result.value dim (NumericalBit.product q A B).value := by
 rw [product_stage_result]
 exact product_rep H large a b dim room fits A B ar br

theorem power_core_exact {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
 (x : Word q) (H : Heap q) (a : Word q) (safe : Safe H a dim x.val)
 (room : H.next+powerNodes n x.val<2^q) (A : Dense n) (ar : MatrixRep H a dim A) :
 MatrixRep (powerCore large dim x H a safe room).result.heap
 (powerCore large dim x H a safe room).result.value dim (NumericalBit.binary q A x.val).value := by
 induction x using (measure (fun z : Word q=>z.val)).wf.induction generalizing H a with
 | h x ih =>
  by_cases zero : x.val=0
  · have res : (powerCore large dim x H a safe room).result=
      (powerEmpty H large dim a (by simpa only [zero] using room)).result := by
      rw [powerCore,dif_pos zero,zero_result]
    rw [res,power_empty_result H large dim a _ (by simpa only [zero,powerNodes,depth_zero,Nat.one_mul,stride,Nat.add_assoc] using room)]
    rw [NumericalBit.binary,dif_pos zero]
    exact identity_rep H large dim _
  · let divided:=halfWord x
    let half:=powerCore large dim divided.value H a (safe_half H a dim x.val safe)
      (count_room_half n x.val H.next (2^q) zero room)
    have hr:=ih divided.value (by exact Nat.div_lt_self (by omega) (by decide))
      H a (safe_half H a dim x.val safe) (count_room_half n x.val H.next (2^q) zero room) ar
    let square:=productStage half.result.heap large dim half.result.value half.result.value
      (count_room_square n x.val H.next half.result.heap.next (2^q) zero half.next_le room)
      (square_fits H large dim a x.val safe half)
    have sr:=stage_rep half.result.heap large dim half.result.value half.result.value
      (count_room_square n x.val H.next half.result.heap.next (2^q) zero half.next_le room)
      (square_fits H large dim a x.val safe half)
      (NumericalBit.binary q A (x.val/2)).value (NumericalBit.binary q A (x.val/2)).value hr hr
    have ab:=matrix_rep_extension (extension_trans half.extended square.extended) a dim A ar
    by_cases even : x.val%2=0
    · rw [powerCore,dif_neg zero]
      dsimp only
      rw [dif_pos (show (parityWord x).value=0 from even),even_result]
      rw [NumericalBit.binary,dif_neg zero]
      dsimp only [halfBits,parityBits]
      rw [if_pos even]
      exact sr
    · have lr:=stage_rep square.result.heap large dim square.result.value a
        (count_room_odd n x.val H.next half.result.heap.next square.result.heap.next (2^q) zero half.next_le square.next_eq room)
        (odd_fits H large dim a x.val safe half square) _ A sr ab
      rw [powerCore,dif_neg zero]
      dsimp only
      rw [dif_neg (show (parityWord x).value≠0 from even),odd_result]
      rw [NumericalBit.binary,dif_neg zero]
      dsimp only [halfBits,parityBits]
      rw [if_neg even]
      exact lr
end Ohlc.PowerStore
