import RankedStore.Stages

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore
attribute [local irreducible] putIndex readIndex rankLe

def insertEmpty {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (x : Fin n) (ptr : Word q) (source : Valid H large dim ptr 0) (room : H.next+1<2^q) :
    IndexResult H large dim 1 1 64 := by
    let raw:=putIndex H large dim x ptr (show H.next+1<2^q by omega)
    let result : Action q (Word q):=⟨raw.value,raw.heap,raw.bitOperations+8*fee q⟩
    refine ⟨result,?_,?_,?_,?_,?_⟩
    · change Extension H raw.heap
      exact put_index_extension H large dim x ptr (show H.next+1<2^q by omega)
    · change raw.heap.next≤_;dsimp only [raw];rw [put_index_next];omega
    · change raw.heap.allocatedWords≤_;dsimp only [raw];rw [put_index_words];omega
    · obtain ⟨xs,len,rep⟩:=source
      exact ⟨x::xs,by simp only [List.length_cons];omega,
        put_index_rep H large dim x ptr (show H.next+1<2^q by omega) xs rep⟩
    · have h:=put_index_cost H large dim x ptr (show H.next+1<2^q by omega)
      change raw.bitOperations+8*fee q≤_
      change raw.bitOperations≤_ at h
      omega

def insertBefore {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (x : Fin n) (ptr : Word q) (m : Nat) (source : Valid H large dim ptr (m+1))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q) :
    IndexResult H large dim (m+2) (m+2) (64*(m+2)) := by
  let raw:=putIndex H large dim x ptr (show H.next+1<2^q by omega)
  let result : Action q (Word q):=⟨raw.value,raw.heap,readCost+testCost+raw.bitOperations+12*fee q⟩
  refine ⟨result,?_,?_,?_,?_,?_⟩
  · change Extension H raw.heap
    exact put_index_extension H large dim x ptr (show H.next+1<2^q by omega)
  · change raw.heap.next≤_;dsimp only [raw];rw [put_index_next];omega
  · change raw.heap.allocatedWords≤_;dsimp only [raw];rw [put_index_words];omega
  · obtain ⟨xs,len,rep⟩:=source
    exact ⟨x::xs,by simp only [List.length_cons];omega,
      put_index_rep H large dim x ptr (show H.next+1<2^q by omega) xs rep⟩
  · have c:=put_index_cost H large dim x ptr (show H.next+1<2^q by omega)
    change raw.bitOperations≤15*fee q at c
    change readCost+testCost+raw.bitOperations+12*fee q≤_
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at readCharge testCharge c ⊢
    omega

def insertAfter {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (head : Fin n) (m : Nat) (sub : IndexResult H large dim (m+1) (m+1) (64*(m+1)))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q) :
    IndexResult H large dim (m+2) (m+2) (64*(m+2)) := by
  let room2 : sub.result.heap.next+1<2^q:=by have h:=sub.next_le;omega
  let raw:=putIndex sub.result.heap large dim head sub.result.value room2
  let result : Action q (Word q):=⟨raw.value,raw.heap,
    readCost+testCost+sub.result.bitOperations+raw.bitOperations+12*fee q⟩
  refine ⟨result,?_,?_,?_,?_,?_⟩
  · change Extension H raw.heap
    exact extension_trans sub.extended (put_index_extension sub.result.heap large dim head sub.result.value room2)
  · change raw.heap.next≤_;dsimp only [raw];rw [put_index_next];have h:=sub.next_le;omega
  · change raw.heap.allocatedWords≤_;dsimp only [raw];rw [put_index_words];have h:=sub.words_le;omega
  · obtain ⟨ys,len,rep⟩:=sub.valid
    exact ⟨head::ys,by simp only [List.length_cons];omega,
      put_index_rep sub.result.heap large dim head sub.result.value room2 ys rep⟩
  · have c:=put_index_cost sub.result.heap large dim head sub.result.value room2
    have d:=sub.charged
    change raw.bitOperations≤15*fee q at c
    change readCost+testCost+sub.result.bitOperations+raw.bitOperations+12*fee q≤_
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at readCharge testCharge c d ⊢
    omega

theorem before_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (x : Fin n) (ptr : Word q) (m : Nat) (source : Valid H large dim ptr (m+1))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q) :
    (insertBefore H large dim x ptr m source room readCost testCost readCharge testCharge).result=
      let raw:=putIndex H large dim x ptr (show H.next+1<2^q by omega)
      ⟨raw.value,raw.heap,readCost+testCost+raw.bitOperations+12*fee q⟩:=rfl

theorem after_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (head : Fin n) (m : Nat) (sub : IndexResult H large dim (m+1) (m+1) (64*(m+1)))
    (room : H.next+m+2<2^q) (readCost testCost : Nat)
    (readCharge : readCost=10*fee q) (testCharge : testCost≤11*fee q) :
    (insertAfter H large dim head m sub room readCost testCost readCharge testCharge).result=
      let raw:=putIndex sub.result.heap large dim head sub.result.value (show sub.result.heap.next+1<2^q by have h:=sub.next_le;omega)
      ⟨raw.value,raw.heap,readCost+testCost+sub.result.bitOperations+raw.bitOperations+12*fee q⟩:=rfl

end RankedStore
end Ohlc
