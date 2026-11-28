import Ohlc.LoopTheorem

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Frontend
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Arena object kind 7: finite signed price wire and a tail reference.
    This object is input/cache data, never a physical graph edge. -/
def priceOffset {q : Nat} (large : 12<2^q) (i : Fin 3) : Word q :=
  ⟨i.val+2,by have h:=i.isLt; omega⟩

def priceField {q : Nat} (wire : Wire q) (tail : Word q) (i : Fin 3) : Word q :=
  if i.val=0 then wire.tag else if i.val=1 then wire.payload else tail

def putPrice {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) : Action q (Word q) :=
  let encoded:=encodeIntegerBits (by omega) z fits
  let node:=allocate H ⟨7,by omega⟩ 3 (by omega) room
    (fun i=>⟨priceField encoded.value tail i,2*fee q⟩)
  ⟨node.value,node.heap,encoded.bitOperations+node.bitOperations+4*fee q⟩

structure PriceNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (wire : Wire q) (tail : Word q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=7
  length : (H.memory ptr ⟨1,by omega⟩).val=3
  fields : ∀i : Fin 3,H.memory ptr (priceOffset large i)=priceField wire tail i

theorem put_price_next {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) :
    (putPrice H large z fits tail room).heap.next=H.next+1 := by
  dsimp only [putPrice]; rw [allocate_next]

theorem put_price_words {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) :
    (putPrice H large z fits tail room).heap.allocatedWords=H.allocatedWords+5 := by
  dsimp only [putPrice]; rw [allocate_words]

theorem put_price_extension {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) :
    Extension H (putPrice H large z fits tail room).heap := by
  dsimp only [putPrice]
  exact allocate_extension H ⟨7,by omega⟩ 3 (by omega) room
    (fun i=>⟨priceField (encodeIntegerBits (by omega) z fits).value tail i,2*fee q⟩)

theorem put_price_rep {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) :
    PriceNode (putPrice H large z fits tail room).heap large (putPrice H large z fits tail room).value
      (encodeWeight q (by omega) (.finite z) fits) tail := by
  dsimp only [putPrice]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i
    dsimp only [priceOffset]
    rw [allocate_payload]
    rfl

theorem put_price_cost {q : Nat} (H : Heap q) (large : 12<2^q) (z : Int)
    (fits : Fits q (.finite z)) (tail : Word q) (room : H.next+1<2^q) :
    (putPrice H large z fits tail room).bitOperations≤27*fee q := by
  have h:=allocate_cost H ⟨7,by omega⟩ 3 (by omega) room
    (fun i=>⟨priceField (encodeIntegerBits (by omega) z fits).value tail i,2*fee q⟩)
    (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [putPrice,encodeIntegerBits] at h ⊢
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at h ⊢
  omega

def getPrice {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Int × Word q) :=
  let tag:=readWord H ptr (priceOffset large 0)
  let payload:=readWord H ptr (priceOffset large 1)
  let tail:=readWord H ptr (priceOffset large 2)
  ⟨(finiteDecode ⟨tag.value,payload.value⟩,tail.value),
    tag.bitOperations+payload.bitOperations+tail.bitOperations+6*fee q⟩

theorem get_price_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (wire : Wire q) (tail : Word q) (rep : PriceNode H large ptr wire tail) :
    (getPrice H large ptr).value=(finiteDecode wire,tail) := by
  have h0:=rep.fields 0; have h1:=rep.fields 1; have h2:=rep.fields 2
  dsimp only [getPrice,readWord]
  rw [h0,h1,h2]
  cases wire; rfl

theorem get_price_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getPrice H large ptr).bitOperations=9*fee q := by
  dsimp only [getPrice,readWord]; omega

theorem price_node_extension {q : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (ptr : Word q) (wire : Wire q) (tail : Word q)
    (rep : PriceNode H large ptr wire tail) : PriceNode J large ptr wire tail := by
  exact ⟨by have a:=ext.next; have h:=rep.live; omega,
    by rw [ext.frame ptr rep.live]; exact rep.tag,
    by rw [ext.frame ptr rep.live]; exact rep.length,
    fun i=>(ext.frame ptr rep.live _).trans (rep.fields i)⟩

inductive PricesRep {q : Nat} (H : Heap q) (large : 12<2^q) : Word q → List Int → Prop
  | nil : PricesRep H large (zeroWord q) []
  | cons (ptr tail : Word q) (wire : Wire q) (z : Int) (zs : List Int)
      (node : PriceNode H large ptr wire tail) (decode : finiteDecode wire=z)
      (rest : PricesRep H large tail zs) : PricesRep H large ptr (z::zs)

theorem prices_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (ptr : Word q) (zs : List Int) (rep : PricesRep H large ptr zs) :
    PricesRep J large ptr zs := by
  induction rep with
  | nil => exact .nil
  | cons ptr tail wire z zs node decode rest ih =>
    exact .cons ptr tail wire z zs (price_node_extension ext large ptr wire tail node) decode ih

theorem price_list_head {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (z : Int) (zs : List Int) (rep : PricesRep H large ptr (z::zs)) :
    (getPrice H large ptr).value.1=z ∧ PricesRep H large (getPrice H large ptr).value.2 zs := by
  cases rep with
  | cons ptr tail wire _ _ node decode rest =>
    rw [get_price_value H large ptr wire tail node,decode]
    exact ⟨rfl,rest⟩

theorem price_node_nonzero {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (wire : Wire q) (tail : Word q) (rep : PriceNode H large ptr wire tail)
    (empty_null : ∀o,H.memory (zeroWord q) o=zeroWord q) : ptr≠zeroWord q := by
  intro eq
  have tag:=rep.tag
  rw [eq,empty_null] at tag
  change 0=7 at tag
  contradiction

end Frontend
end Ohlc

