import Ohlc.ArenaCandidateFits

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

def nodeOffset {q : Nat} (large : 12<2^q) (i : Fin 9) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩

/-- Fixed-width signed wire construction: sign discrimination, magnitude copy,
    two field writes and fixed control each receive a word-operation fee. -/
def encodeIntegerBits {q : Nat} (large : 2<2^q) (z : Int) (fit : Fits q (.finite z)) : BitWork (Wire q) :=
  ⟨encodeWeight q large (.finite z) fit,6*fee q⟩

def encodeCodeBits {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) : BitWork (CodePacket q) :=
  let peak := encodeIntegerBits (by omega) (livePeak (codeLive e)) fit.2.1
  let finalPeak := encodeIntegerBits (by omega) (codeValue e) fit.2.2
  ⟨⟨⟨codeTag e,by cases e <;> dsimp only [codeTag] <;> omega⟩,⟨codeIndex e,fit.1⟩,
    ⟨match codeLive e with | .waiting => 0 | .active _ => 1,by split <;> omega⟩,
    peak.value,finalPeak.value,⟨if codeFlag e then 1 else 0,by split <;> omega⟩⟩,
    peak.bitOperations+finalPeak.bitOperations+28*fee q⟩

theorem encode_code_bits_value {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) :
    (encodeCodeBits large e fit).value=encodeCode large e fit := rfl

theorem encode_code_bits_cost {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) :
    (encodeCodeBits large e fit).bitOperations=40*fee q := by
  dsimp only [encodeCodeBits,encodeIntegerBits]; omega

def nodeField {q : Nat} (p : CodePacket q) (tail : Word q) (i : Fin 9) : Word q :=
  if h : i.val<8 then codeField p ⟨i.val,h⟩ else tail

def storeCodeNode {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) : Action q (Word q) :=
  let packet := encodeCodeBits large e fit
  let obj := allocate H ⟨5,by omega⟩ 9 (by omega) room (fun i => ⟨nodeField packet.value tail i,2*fee q⟩)
  ⟨obj.value,obj.heap,packet.bitOperations+obj.bitOperations+4*fee q⟩

structure NodeRep {q : Nat} (H : Heap q) (p : Word q) (large : 12<2^q)
    (packet : CodePacket q) (tail : Word q) : Prop where
  live : p.val<H.next
  kind : (H.memory p (zeroWord q)).val=5
  length : (H.memory p ⟨1,by omega⟩).val=9
  fields : ∀i : Fin 9,H.memory p (nodeOffset large i)=nodeField packet tail i

theorem store_node_next {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) : (storeCodeNode H large e fit tail room).heap.next=H.next+1 := by
  dsimp only [storeCodeNode]; rw [allocate_next]

theorem store_node_words {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) :
    (storeCodeNode H large e fit tail room).heap.allocatedWords=H.allocatedWords+11 := by
  dsimp only [storeCodeNode]; rw [allocate_words]

theorem store_node_extension {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) : Extension H (storeCodeNode H large e fit tail room).heap := by
  dsimp only [storeCodeNode]
  exact allocate_extension H ⟨5,by omega⟩ 9 (by omega) room
    (fun i => ⟨nodeField (encodeCodeBits large e fit).value tail i,2*fee q⟩)

theorem store_node_rep {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) :
    NodeRep (storeCodeNode H large e fit tail room).heap (storeCodeNode H large e fit tail room).value
      large (encodeCode large e fit) tail := by
  dsimp only [storeCodeNode]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i
    dsimp only [nodeOffset]
    rw [allocate_payload,encode_code_bits_value]

theorem store_node_cost {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) :
    (storeCodeNode H large e fit tail room).bitOperations≤100*fee q := by
  have h := allocate_cost H ⟨5,by omega⟩ 9 (by omega) room
    (fun i => ⟨nodeField (encodeCode large e fit) tail i,2*fee q⟩) (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [storeCodeNode]
  rw [encode_code_bits_cost,encode_code_bits_value]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at h ⊢
  omega

def readCodeNode {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) : BitWork (Code × Word q) :=
  let r0 := readWord H p (nodeOffset large 0)
  let r1 := readWord H p (nodeOffset large 1)
  let r2 := readWord H p (nodeOffset large 2)
  let r3 := readWord H p (nodeOffset large 3)
  let r4 := readWord H p (nodeOffset large 4)
  let r5 := readWord H p (nodeOffset large 5)
  let r6 := readWord H p (nodeOffset large 6)
  let r7 := readWord H p (nodeOffset large 7)
  let r8 := readWord H p (nodeOffset large 8)
  ⟨(decodeCode ⟨r0.value,r1.value,r2.value,⟨r3.value,r4.value⟩,⟨r5.value,r6.value⟩,r7.value⟩,r8.value),
    r0.bitOperations+r1.bitOperations+r2.bitOperations+r3.bitOperations+r4.bitOperations+
      r5.bitOperations+r6.bitOperations+r7.bitOperations+r8.bitOperations+16*fee q⟩

theorem read_node_value {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (packet : CodePacket q) (tail : Word q) (rep : NodeRep H p large packet tail) :
    (readCodeNode H large p).value=(decodeCode packet,tail) := by
  have a0:=rep.fields 0; have a1:=rep.fields 1; have a2:=rep.fields 2
  have a3:=rep.fields 3; have a4:=rep.fields 4; have a5:=rep.fields 5
  have a6:=rep.fields 6; have a7:=rep.fields 7; have a8:=rep.fields 8
  dsimp only [readCodeNode,readWord]
  rw [a0,a1,a2,a3,a4,a5,a6,a7,a8]
  cases packet; rfl

theorem read_node_cost {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) :
    (readCodeNode H large p).bitOperations=25*fee q := by
  dsimp only [readCodeNode,readWord]; omega

theorem node_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (p : Word q)
    (large : 12<2^q) (packet : CodePacket q) (tail : Word q) (rep : NodeRep H p large packet tail) :
    NodeRep J p large packet tail := by
  have mono:=ext.next
  exact ⟨by have h:=rep.live; omega,by rw [ext.frame p rep.live]; exact rep.kind,
    by rw [ext.frame p rep.live]; exact rep.length,fun i => (ext.frame p rep.live _).trans (rep.fields i)⟩

end Arena
end Ohlc
