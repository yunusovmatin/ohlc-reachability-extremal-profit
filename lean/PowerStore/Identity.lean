import PowerStore.Base
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

theorem diagonal_fits (q : Nat) {n : Nat} (i j : Fin n) : Fits q (if i=j then .finite 0 else .infinity) := by
 split
 · change (0 : Nat)<2^q;exact Nat.two_pow_pos _
 · trivial

def diagonal {q n : Nat} (large : 12<2^q) (i j : Fin n) : BitWork (Wire q):=
 encoded large ⟨if i=j then .finite 0 else .infinity,2*fee q⟩ (diagonal_fits q i j)

def identityStored {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : Action q (Word q):=
 materialise H large dim room (diagonal large)

theorem identity_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : MatrixRep (identityStored H large dim room).heap
 (identityStored H large dim room).value dim (NumericalBit.identity q n).value := by
 have rep:=materialise_rep H large dim room (diagonal large)
 have val : (fun i j=>decodeWire (diagonal large i j).value)=
  (fun i j : Fin n=>if i=j then .finite 0 else .infinity):=by
  funext i j;exact encoded_value large _ _
 rw [val] at rep
 simpa only [NumericalBit.identity_value,identity_work_value,denseIdentity,identity] using rep

theorem identity_valid {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : MatrixValid (identityStored H large dim room).heap
 (identityStored H large dim room).value dim 0 :=
 ⟨(NumericalBit.identity q n).value,identity_rep H large dim room,
  by rw [NumericalBit.identity_value];exact identity_bounded n⟩

theorem identity_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : Extension H (identityStored H large dim room).heap:=
 materialise_extension H large dim room _

theorem identity_next {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : (identityStored H large dim room).heap.next=H.next+stride n:=by
 rw [identityStored,materialise_next];rfl

theorem identity_words {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : (identityStored H large dim room).heap.allocatedWords=H.allocatedWords+footprint n:=
 by rw [identityStored,materialise_words];dsimp only [footprint];omega

theorem identity_charge (n F C : Nat) (h : C≤2*n*n*(8*F)+(16*n*n+46*n+22)*F) :
 C≤100*(n+1)^2*F := by grind

theorem identity_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (room : H.next+2*n+1<2^q) : (identityStored H large dim room).bitOperations≤100*(n+1)^2*fee q := by
 have h:=materialise_cost H large dim room (diagonal large) (8*fee q) (fun _ _=>by change 2*fee q+6*fee q≤8*fee q;omega)
 exact identity_charge n (fee q) _ h
end Ohlc.PowerStore
