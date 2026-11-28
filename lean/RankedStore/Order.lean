import RankedStore.Generate

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

theorem order_charge_join (n F G S : Nat) (g : G≤32*(n+1)*F) (s : S≤256*(n+1)^2*F) :
    G+S+32*F≤320*(n+1)^2*F := by grind

def order {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (labels : Word q)
    (room : H.next+n+n^2<2^q) : IndexResult H large dim n (n+n^2) (320*(n+1)^2) := by
  let gen:=generate H large dim (show H.next+n<2^q by omega)
  let sorted:=sortCore large dim labels n gen.result.heap gen.result.value gen.valid (by have h:=gen.next_le;omega)
  let result : Action q (Word q):=⟨sorted.result.value,sorted.result.heap,
    gen.result.bitOperations+sorted.result.bitOperations+32*fee q⟩
  refine ⟨result,extension_trans gen.extended sorted.extended,?_,?_,sorted.valid,?_⟩
  · have a:=gen.next_le;have b:=sorted.next_le
    change sorted.result.heap.next≤_;omega
  · have a:=gen.words_le;have b:=sorted.words_le
    change sorted.result.heap.allocatedWords≤_
    simp only [Nat.mul_add] at *;omega
  · exact order_charge_join n (fee q) gen.result.bitOperations sorted.result.bitOperations gen.charged sorted.charged

theorem order_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (labels : Word q)
    (room : H.next+n+n^2<2^q) :
    (order H large dim labels room).result=
      let gen:=generate H large dim (show H.next+n<2^q by omega)
      let sorted:=sortCore large dim labels n gen.result.heap gen.result.value gen.valid (by have h:=gen.next_le;omega)
      ⟨sorted.result.value,sorted.result.heap,gen.result.bitOperations+sorted.result.bitOperations+32*fee q⟩:=rfl

attribute [local irreducible] generate sortCore order

theorem order_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (labels : Word q)
    (room : H.next+n+n^2<2^q) (live : labels.val<H.next) :
    IndexRep (order H large dim labels room).result.heap large dim (order H large dim labels room).result.value
      (NumericalBit.sort q (labelView H labels dim) (NumericalBit.indices q n).value).value := by
  let gen:=generate H large dim (show H.next+n<2^q by omega)
  let sortRoom : gen.result.heap.next+n^2<2^q:=by have h:=gen.next_le;omega
  have genRep:=generate_indices_exact H large dim (show H.next+n<2^q by omega)
  have genLive : labels.val<gen.result.heap.next:=Nat.lt_of_lt_of_le live gen.extended.next
  have result:=sort_core_exact large dim labels n gen.result.heap gen.result.value gen.valid sortRoom genLive
    (NumericalBit.indices q n).value (by rw [NumericalBit.indices_length]) genRep
  have view:=label_view_frame gen.extended labels live dim
  rw [view] at result
  rw [order_result]
  exact result

theorem order_dimension_congr {q : Nat} (H : Heap q) (large : 12<2^q) (labels : Word q)
    (n m : Nat) (eq : n=m) (dn : Dimension q n) (dm : Dimension q m)
    (rn : H.next+n+n^2<2^q) (rm : H.next+m+m^2<2^q) :
    (order H large dn labels rn).result=(order H large dm labels rm).result := by
  subst m;rfl

end RankedStore
end Ohlc
