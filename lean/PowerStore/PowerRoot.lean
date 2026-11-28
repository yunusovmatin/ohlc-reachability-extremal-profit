import PowerStore.Exact
set_option autoImplicit false
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

theorem stored_binary_power_root {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
 (x : Word q) (H : Heap q) (a : Word q) (safe : Safe H a dim x.val)
 (room : H.next+powerNodes n x.val<2^q) :
 let out:=(powerCore large dim x H a safe room).result
 (∀A : Dense n,MatrixRep H a dim A→MatrixRep out.heap out.value dim (NumericalBit.binary q A x.val).value) ∧
 Extension H out.heap ∧ out.value.val<out.heap.next ∧ out.heap.next<2^q ∧
 out.heap.next≤H.next+powerNodes n x.val ∧ out.heap.allocatedWords≤H.allocatedWords+powerWords n x.val ∧
 out.bitOperations≤1024*(n+1)^3*(binaryDepth x.val+1)*fee q := by
 let out:=powerCore large dim x H a safe room
 have sem:=power_core_exact large dim x H a safe room
 obtain ⟨M,av,data⟩:=safe
 obtain ⟨A,ar,ab⟩:=av
 exact ⟨sem,out.extended,(sem A ar).live,Nat.lt_of_le_of_lt out.next_le room,out.next_le,out.words_le,out.charged⟩
end Ohlc.PowerStore
