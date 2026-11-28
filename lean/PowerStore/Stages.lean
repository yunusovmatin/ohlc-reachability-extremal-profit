import PowerStore.Results
import PowerStore.Algebra
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

theorem square_fits {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (safe : Safe H a dim t) (half : PowerResult H large dim a (t/2)) :
 ∀i j,Fits q (dot half.result.heap half.result.value half.result.value dim i j n (Nat.le_refl _)).value := by
 obtain ⟨M,av,data⟩:=safe
 have hb:=half.bounded M av
 exact valid_product_fits half.result.heap half.result.value half.result.value dim hb hb
  (Nat.lt_of_le_of_lt (square_count t M) data)

theorem odd_fits {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (safe : Safe H a dim t) (half : PowerResult H large dim a (t/2))
 (square : ProductResult half.result.heap large dim half.result.value half.result.value) :
 ∀i j,Fits q (dot square.result.heap square.result.value a dim i j n (Nat.le_refl _)).value := by
 obtain ⟨M,av,data⟩:=safe
 have hb:=half.bounded M av
 have sb:=square.bounded _ _ hb hb
 have ab:=matrix_valid_extension (extension_trans half.extended square.extended) a dim av
 exact valid_product_fits square.result.heap square.result.value a dim sb ab
  (Nat.lt_of_le_of_lt (odd_count t M) data)

attribute [local irreducible] MatrixStore.product

def finishEven {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (nz : t≠0) (even : t%2=0) (half : PowerResult H large dim a (t/2))
 (square : ProductResult half.result.heap large dim half.result.value half.result.value)
 (hc pc : Nat) (controls : hc+pc≤10*fee q) : PowerResult H large dim a t := by
 let result : Action q (Word q):=⟨square.result.value,square.result.heap,
  hc+half.result.bitOperations+square.result.bitOperations+pc+16*fee q⟩
 refine ⟨result,extension_trans half.extended square.extended,?_,?_,?_,?_⟩
 · exact (count_finish n t H.next half.result.heap.next square.result.heap.next
     (square.result.heap.next+stride n) nz half.next_le square.next_eq rfl).1
 · exact (words_finish n t H.allocatedWords half.result.heap.allocatedWords square.result.heap.allocatedWords
     (square.result.heap.allocatedWords+footprint n) nz half.words_le square.words_eq rfl).1
 · intro M av
   have sb:=square.bounded _ _ (half.bounded M av) (half.bounded M av)
   rw [even_count_eq t M even] at sb
   exact sb
 · have h:=power_charge_step n t (fee q) half.result.bitOperations square.result.bitOperations 0 (hc+pc)
     nz half.charged square.charged (Nat.zero_le _) controls
   change hc+half.result.bitOperations+square.result.bitOperations+pc+16*fee q≤_
   omega

def finishOdd {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (nz : t≠0) (odd : t%2≠0) (half : PowerResult H large dim a (t/2))
 (square : ProductResult half.result.heap large dim half.result.value half.result.value)
 (last : ProductResult square.result.heap large dim square.result.value a)
 (hc pc : Nat) (controls : hc+pc≤10*fee q) : PowerResult H large dim a t := by
 let result : Action q (Word q):=⟨last.result.value,last.result.heap,
  hc+half.result.bitOperations+square.result.bitOperations+pc+last.result.bitOperations+16*fee q⟩
 refine ⟨result,extension_trans (extension_trans half.extended square.extended) last.extended,?_,?_,?_,?_⟩
 · exact (count_finish n t H.next half.result.heap.next square.result.heap.next last.result.heap.next
     nz half.next_le square.next_eq last.next_eq).2
 · exact (words_finish n t H.allocatedWords half.result.heap.allocatedWords square.result.heap.allocatedWords last.result.heap.allocatedWords
     nz half.words_le square.words_eq last.words_eq).2
 · intro M av
   have sb:=square.bounded _ _ (half.bounded M av) (half.bounded M av)
   have ab:=matrix_valid_extension (extension_trans half.extended square.extended) a dim av
   have lb:=last.bounded _ _ sb ab
   rw [odd_count_eq t M odd] at lb
   exact lb
 · have h:=power_charge_step n t (fee q) half.result.bitOperations square.result.bitOperations last.result.bitOperations (hc+pc)
     nz half.charged square.charged last.charged controls
   change hc+half.result.bitOperations+square.result.bitOperations+pc+last.result.bitOperations+16*fee q≤_
   omega

theorem even_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (nz : t≠0) (even : t%2=0) (half : PowerResult H large dim a (t/2))
 (square : ProductResult half.result.heap large dim half.result.value half.result.value)
 (hc pc : Nat) (controls : hc+pc≤10*fee q) :
 (finishEven H large dim a t nz even half square hc pc controls).result=
 ⟨square.result.value,square.result.heap,hc+half.result.bitOperations+square.result.bitOperations+pc+16*fee q⟩:=rfl

theorem odd_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat)
 (nz : t≠0) (odd : t%2≠0) (half : PowerResult H large dim a (t/2))
 (square : ProductResult half.result.heap large dim half.result.value half.result.value)
 (last : ProductResult square.result.heap large dim square.result.value a)
 (hc pc : Nat) (controls : hc+pc≤10*fee q) :
 (finishOdd H large dim a t nz odd half square last hc pc controls).result=
 ⟨last.result.value,last.result.heap,hc+half.result.bitOperations+square.result.bitOperations+pc+last.result.bitOperations+16*fee q⟩:=rfl
end Ohlc.PowerStore
