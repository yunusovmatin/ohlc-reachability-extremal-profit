import PowerStore.ResourceState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore
attribute [local irreducible] productStage resourceEmpty resourceFinish

def resourceCore {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z u : Word q) (x : Word q)
 (safe : ResourceSafe H z u dim x.val) (room : H.next+resourceNodes n x.val<2^q) : ResourceResult H large dim x.val :=
 if x.val=0 then resourceEmpty H large dim z x.val else
 let left:=productStage H large dim z u (resource_first_room n x.val H.next (2^q) room)
  (resource_left_fits H z u dim x.val safe)
 let block:=productStage left.result.heap large dim left.result.value z
  (resource_second_room n x.val H.next left.result.heap.next (2^q) left.next_eq room)
  (resource_block_fits H large z u dim x.val safe left)
 let power:=powerCore large dim x block.result.heap block.result.value
  (resource_power_safe H large z u dim x.val safe left block)
  (resource_power_room n x.val H.next left.result.heap.next block.result.heap.next (2^q) left.next_eq block.next_eq room)
 resourceFinish H large dim z u x.val left block power

theorem resource_core_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z u : Word q) (x : Word q)
 (safe : ResourceSafe H z u dim x.val) (room : H.next+resourceNodes n x.val<2^q)
 (Z U : Dense n) (zr : MatrixRep H z dim Z) (ur : MatrixRep H u dim U) :
 MatrixRep (resourceCore H large dim z u x safe room).result.heap
 (resourceCore H large dim z u x safe room).result.value dim (NumericalBit.resource q Z U x.val).value := by
 by_cases zero : x.val=0
 · rw [resourceCore,if_pos zero,resource_empty_result,NumericalBit.resource,if_pos zero]
   exact zr
 · let left:=productStage H large dim z u (resource_first_room n x.val H.next (2^q) room)
    (resource_left_fits H z u dim x.val safe)
   let block:=productStage left.result.heap large dim left.result.value z
    (resource_second_room n x.val H.next left.result.heap.next (2^q) left.next_eq room)
    (resource_block_fits H large z u dim x.val safe left)
   have lr:=stage_rep H large dim z u (resource_first_room n x.val H.next (2^q) room)
    (resource_left_fits H z u dim x.val safe) Z U zr ur
   have ze:=matrix_rep_extension left.extended z dim Z zr
   have br:=stage_rep left.result.heap large dim left.result.value z
    (resource_second_room n x.val H.next left.result.heap.next (2^q) left.next_eq room)
    (resource_block_fits H large z u dim x.val safe left) _ Z lr ze
   have pr:=power_core_exact large dim x block.result.heap block.result.value
    (resource_power_safe H large z u dim x.val safe left block)
    (resource_power_room n x.val H.next left.result.heap.next block.result.heap.next (2^q) left.next_eq block.next_eq room) _ br
   rw [resourceCore,if_neg zero,resource_finish_result,NumericalBit.resource,if_neg zero]
   exact pr
end Ohlc.PowerStore
