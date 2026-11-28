import Ohlc.CacheClipping

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

structure ParameterData where
  E : Int
  d : Int
  K : Nat
  count : Nat
  G : Int
  deriving DecidableEq,Repr

def ParameterFits (q : Nat) (p : ParameterData) : Prop :=
  Fits q (.finite p.E) ∧ Fits q (.finite p.d) ∧ p.K<2^q ∧ p.count<2^q ∧ Fits q (.finite p.G)

structure ParameterPacket (q : Nat) where
  entry : Wire q
  distance : Wire q
  quota : Word q
  count : Word q
  high : Wire q

def parameterField {q : Nat} (p : ParameterPacket q) (i : Fin 8) : Word q :=
  match i.val with
  | 0 => p.entry.tag | 1 => p.entry.payload | 2 => p.distance.tag | 3 => p.distance.payload
  | 4 => p.quota | 5 => p.count | 6 => p.high.tag | _ => p.high.payload

def parameterOffset {q : Nat} (large : 12<2^q) (i : Fin 8) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩

def decodeParameters {q : Nat} (p : ParameterPacket q) : ParameterData :=
  ⟨finiteDecode p.entry,finiteDecode p.distance,p.quota.val,p.count.val,finiteDecode p.high⟩

def encodeParameters {q : Nat} (large : 12<2^q) (p : ParameterData) (fits : ParameterFits q p) :
    BitWork (ParameterPacket q) :=
  let e:=encodeIntegerBits (by omega) p.E fits.1
  let d:=encodeIntegerBits (by omega) p.d fits.2.1
  let g:=encodeIntegerBits (by omega) p.G fits.2.2.2.2
  ⟨⟨e.value,d.value,⟨p.K,fits.2.2.1⟩,⟨p.count,fits.2.2.2.1⟩,g.value⟩,
    e.bitOperations+d.bitOperations+g.bitOperations+16*fee q⟩

theorem encode_parameters_value {q : Nat} (large : 12<2^q) (p : ParameterData) (fits : ParameterFits q p) :
    decodeParameters (encodeParameters large p fits).value=p := by
  simp only [decodeParameters,encodeParameters,encodeIntegerBits,finite_decode_encode]

theorem encode_parameters_cost {q : Nat} (large : 12<2^q) (p : ParameterData) (fits : ParameterFits q p) :
    (encodeParameters large p fits).bitOperations=34*fee q := by
  dsimp only [encodeParameters,encodeIntegerBits]; omega

structure ParameterNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : ParameterPacket q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=8
  length : (H.memory ptr ⟨1,by omega⟩).val=8
  fields : ∀i : Fin 8,H.memory ptr (parameterOffset large i)=parameterField p i

def ParametersRep {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : ParameterData) : Prop :=
  ∃packet,ParameterNode H large ptr packet ∧ decodeParameters packet=p

def storeParameters {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) : Action q (Word q) :=
  let encoded:=encodeParameters large p fits
  let stored:=allocate H ⟨8,by omega⟩ 8 (by omega) room (fun i=>⟨parameterField encoded.value i,2*fee q⟩)
  ⟨stored.value,stored.heap,encoded.bitOperations+stored.bitOperations+8*fee q⟩

theorem store_parameters_next {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) :
    (storeParameters H large p fits room).heap.next=H.next+1 := by
  dsimp only [storeParameters]; rw [allocate_next]

theorem store_parameters_words {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) :
    (storeParameters H large p fits room).heap.allocatedWords=H.allocatedWords+10 := by
  dsimp only [storeParameters]; rw [allocate_words]

theorem store_parameters_extension {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) :
    Extension H (storeParameters H large p fits room).heap := by
  dsimp only [storeParameters]
  exact allocate_extension H ⟨8,by omega⟩ 8 (by omega) room
    (fun i=>⟨parameterField (encodeParameters large p fits).value i,2*fee q⟩)

theorem store_parameters_rep {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) :
    ParametersRep (storeParameters H large p fits room).heap large (storeParameters H large p fits room).value p := by
  refine ⟨(encodeParameters large p fits).value,?_,encode_parameters_value large p fits⟩
  dsimp only [storeParameters]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i; dsimp only [parameterOffset]; rw [allocate_payload]

theorem store_parameters_cost {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) :
    (storeParameters H large p fits room).bitOperations≤100*fee q := by
  have alloc:=allocate_cost H ⟨8,by omega⟩ 8 (by omega) room
    (fun i=>⟨parameterField (encodeParameters large p fits).value i,2*fee q⟩)
    (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [storeParameters]
  rw [encode_parameters_cost]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at alloc ⊢; omega

def getParameters {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork ParameterData :=
  let r0:=readWord H ptr (parameterOffset large 0)
  let r1:=readWord H ptr (parameterOffset large 1)
  let r2:=readWord H ptr (parameterOffset large 2)
  let r3:=readWord H ptr (parameterOffset large 3)
  let r4:=readWord H ptr (parameterOffset large 4)
  let r5:=readWord H ptr (parameterOffset large 5)
  let r6:=readWord H ptr (parameterOffset large 6)
  let r7:=readWord H ptr (parameterOffset large 7)
  ⟨decodeParameters ⟨⟨r0.value,r1.value⟩,⟨r2.value,r3.value⟩,r4.value,r5.value,⟨r6.value,r7.value⟩⟩,
    r0.bitOperations+r1.bitOperations+r2.bitOperations+r3.bitOperations+r4.bitOperations+
      r5.bitOperations+r6.bitOperations+r7.bitOperations+16*fee q⟩

theorem get_parameters_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : ParameterData)
    (rep : ParametersRep H large ptr p) : (getParameters H large ptr).value=p := by
  obtain ⟨packet,node,dec⟩:=rep
  have h0:=node.fields 0; have h1:=node.fields 1; have h2:=node.fields 2; have h3:=node.fields 3
  have h4:=node.fields 4; have h5:=node.fields 5; have h6:=node.fields 6; have h7:=node.fields 7
  dsimp only [getParameters,readWord]
  rw [h0,h1,h2,h3,h4,h5,h6,h7]
  cases packet; exact dec

theorem get_parameters_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getParameters H large ptr).bitOperations=24*fee q := by
  dsimp only [getParameters,readWord]; omega

theorem parameters_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (ptr : Word q) (p : ParameterData) (rep : ParametersRep H large ptr p) :
    ParametersRep J large ptr p := by
  obtain ⟨packet,node,dec⟩:=rep
  refine ⟨packet,⟨?_,?_,?_,?_⟩,dec⟩
  · have a:=ext.next; have n:=node.live; omega
  · rw [ext.frame ptr node.live]; exact node.tag
  · rw [ext.frame ptr node.live]; exact node.length
  · intro i; rw [ext.frame ptr node.live]; exact node.fields i

structure ParameterStage {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+10
  extended : Extension H result.heap
  represented : ParametersRep result.heap large result.value p
  charge : result.bitOperations≤100*fee q

def parameterStage {q : Nat} (H : Heap q) (large : 12<2^q) (p : ParameterData)
    (fits : ParameterFits q p) (room : H.next+1<2^q) : ParameterStage H large p :=
  ⟨storeParameters H large p fits room,store_parameters_next H large p fits room,
    store_parameters_words H large p fits room,store_parameters_extension H large p fits room,
    store_parameters_rep H large p fits room,store_parameters_cost H large p fits room⟩

attribute [irreducible] parameterStage

end CacheArena
end Ohlc
