import PowerStore.Stages
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore
attribute [local irreducible] productStage finishEven finishOdd powerEmpty zeroResult

def powerCore {q n : Nat} (large : 12<2^q) (dim : Dimension q n) :
 (x : Word q)→(H : Heap q)→(a : Word q)→Safe H a dim x.val→
 H.next+powerNodes n x.val<2^q→PowerResult H large dim a x.val
 | x,H,a,safe,room=>
  if zero : x.val=0 then
   zeroResult H large dim a x.val zero room
  else
   let divided:=halfWord x
   let half:=powerCore large dim divided.value H a (safe_half H a dim x.val safe)
     (count_room_half n x.val H.next (2^q) zero room)
   let square:=productStage half.result.heap large dim half.result.value half.result.value
     (count_room_square n x.val H.next half.result.heap.next (2^q) zero half.next_le room)
     (square_fits H large dim a x.val safe half)
   let parity:=parityWord x
   if even : parity.value=0 then
    finishEven H large dim a x.val zero even half square divided.bitOperations parity.bitOperations (controls_cost large x)
   else
    let last:=productStage square.result.heap large dim square.result.value a
      (count_room_odd n x.val H.next half.result.heap.next square.result.heap.next (2^q) zero half.next_le square.next_eq room)
      (odd_fits H large dim a x.val safe half square)
    finishOdd H large dim a x.val zero even half square last divided.bitOperations parity.bitOperations (controls_cost large x)
termination_by x=>x.val
decreasing_by exact Nat.div_lt_self (by omega) (by decide)
end Ohlc.PowerStore
