import PowerStore.NumericalState
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore
attribute [local irreducible] closureExec resourceCore readEncoded

def numericalCore {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (a u labels : Word q) (x : Word q) (start finish : Fin n)
 (safe : NumericalSafe H a u dim x.val) (room : H.next+numericalNodes n x.val<2^q)
 (live : labels.val<H.next) : NumericalResult H large dim x.val := by
 let cr:=numerical_closure_room n x.val H.next (2^q) room
 let cs:=numerical_closure_safe H a u dim x.val safe
 let closed:=closureExec H large dim a labels cr cs
 have facts:=closure_facts H large dim a labels cr cs live
 let rr:=numerical_resource_room n x.val H.next closed.heap.next (2^q) facts.next_le room
 let rs:=after_closure_safe H large dim a u labels x.val safe cr
 let resource:=resourceCore closed.heap large dim closed.value u x rs rr
 let read:=readEncoded resource.result.heap resource.result.value dim start finish
 let result : Action q Weight:=⟨decodeWire read.value,resource.result.heap,
   closed.bitOperations+resource.result.bitOperations+read.bitOperations+32*fee q⟩
 refine ⟨result,extension_trans facts.extended resource.extended,?_,?_,?_⟩
 · have c : closed.heap.next≤H.next+closureNodes n:=facts.next_le
   have r : resource.result.heap.next≤closed.heap.next+resourceNodes n x.val:=resource.next_le
   change resource.result.heap.next≤H.next+numericalNodes n x.val
   dsimp only [numericalNodes];omega
 · have c : closed.heap.allocatedWords≤H.allocatedWords+closureFootprint n:=facts.words_le
   have r : resource.result.heap.allocatedWords≤closed.heap.allocatedWords+resourceWords n x.val:=resource.words_le
   change resource.result.heap.allocatedWords≤H.allocatedWords+numericalWords n x.val
   dsimp only [numericalWords];omega
 · exact numerical_charge n x.val (fee q) closed.bitOperations resource.result.bitOperations read.bitOperations
    facts.charged resource.charged (read_encoded_cost _ _ _ _ _)

theorem numerical_core_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (a u labels : Word q) (x : Word q) (start finish : Fin n)
 (safe : NumericalSafe H a u dim x.val) (room : H.next+numericalNodes n x.val<2^q) (live : labels.val<H.next)
 (A U : Dense n) (ar : MatrixRep H a dim A) (ur : MatrixRep H u dim U) :
 (numericalCore H large dim a u labels x start finish safe room live).result.value=
 (NumericalBit.core q A U (labelView H labels dim) start finish x.val).value := by
 let cr:=numerical_closure_room n x.val H.next (2^q) room
 let cs:=numerical_closure_safe H a u dim x.val safe
 let closed:=closureExec H large dim a labels cr cs
 have facts:=closure_facts H large dim a labels cr cs live
 let rr:=numerical_resource_room n x.val H.next closed.heap.next (2^q) facts.next_le room
 let rs:=after_closure_safe H large dim a u labels x.val safe cr
 let resource:=resourceCore closed.heap large dim closed.value u x rs rr
 have zr:=facts.exact_value A ar
 have ue:=matrix_rep_extension facts.extended u dim U ur
 have rep:=resource_core_exact closed.heap large dim closed.value u x rs rr _ U zr ue
 have value:=read_encoded_value resource.result.heap resource.result.value dim _ rep start finish
 rw [numericalCore.eq_def]
 dsimp only
 exact value
end Ohlc.PowerStore
