import Ohlc.ArenaProducer

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

def packetField {q : Nat} (p : Packet q) (i : Fin 6) : Word q :=
  match i.val with
  | 0 => p.opcode | 1 => p.row | 2 => p.col | 3 => p.tag | 4 => p.payload | _ => p.reserved

def packetOffset {q : Nat} (large : 12<2^q) (i : Fin 6) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩

def storePacket {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨6,by omega⟩ 6 (by omega) room (fun i => ⟨packetField p i,fee q⟩)

structure PacketRep {q : Nat} (H : Heap q) (ref : Word q) (large : 12<2^q) (p : Packet q) : Prop where
  live : ref.val<H.next
  kind : (H.memory ref (zeroWord q)).val=6
  length : (H.memory ref ⟨1,by omega⟩).val=6
  fields : ∀i : Fin 6,H.memory ref (packetOffset large i)=packetField p i

theorem store_packet_rep {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    PacketRep (storePacket H large p room).heap (storePacket H large p room).value large p := by
  dsimp only [storePacket]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i; dsimp only [packetOffset]; rw [allocate_payload]

theorem store_packet_next {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    (storePacket H large p room).heap.next=H.next+1 := by dsimp only [storePacket]; rw [allocate_next]

theorem store_packet_words {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    (storePacket H large p room).heap.allocatedWords=H.allocatedWords+8 := by dsimp only [storePacket]; rw [allocate_words]

theorem store_packet_extension {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    Extension H (storePacket H large p room).heap := by
  dsimp only [storePacket]
  exact allocate_extension H ⟨6,by omega⟩ 6 (by omega) room (fun i => ⟨packetField p i,fee q⟩)

theorem store_packet_cost {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    (storePacket H large p room).bitOperations≤23*fee q := by
  have h := allocate_cost H ⟨6,by omega⟩ 6 (by omega) room
    (fun i => ⟨packetField p i,fee q⟩) (fee q) (fun _=>Nat.le_refl _)
  dsimp only [storePacket]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at h ⊢
  omega

def loadPacket {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) : BitWork (Packet q) :=
  let a := readWord H p (packetOffset large 0)
  let b := readWord H p (packetOffset large 1)
  let c := readWord H p (packetOffset large 2)
  let d := readWord H p (packetOffset large 3)
  let e := readWord H p (packetOffset large 4)
  let f := readWord H p (packetOffset large 5)
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value⟩,
    a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+12*fee q⟩

theorem load_packet_value {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q)
    (p : Packet q) (rep : PacketRep H ref large p) : (loadPacket H large ref).value=p := by
  have a:=rep.fields 0; have b:=rep.fields 1; have c:=rep.fields 2
  have d:=rep.fields 3; have e:=rep.fields 4; have f:=rep.fields 5
  dsimp only [loadPacket,readWord]
  rw [a,b,c,d,e,f]
  cases p; rfl

theorem load_packet_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) :
    (loadPacket H large ref).bitOperations=18*fee q := by dsimp only [loadPacket,readWord]; omega

def transferPacketBits {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (t : Transfer q n) : BitWork (Packet q) :=
  ⟨encodeTransfer (by omega) dim t,16*fee q⟩

def decodedTransferBits {q n : Nat} (p : Packet q) : BitWork (Transfer q n) :=
  ⟨(decodeTransfer n p).getD .skip,16*fee q⟩

def consumePacket {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q) : Action q (Matrices q) :=
  let loaded := loadPacket H large p
  let decoded := decodedTransferBits (n:=n) loaded.value
  let result := transfer H refs dim room decoded.value
  ⟨result.value,result.heap,loaded.bitOperations+decoded.bitOperations+result.bitOperations+4*fee q⟩

theorem consume_packet_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q)
    (t : Transfer q n) (packet : PacketRep H p large (encodeTransfer (by omega) dim t))
    (D : Scatter.Matrices n) (matrices : PairRep H refs dim D) :
    PairRep (consumePacket H large p refs dim room).heap (consumePacket H large p refs dim room).value dim
      (transferValue D t) := by
  dsimp only [consumePacket,decodedTransferBits]
  rw [load_packet_value H large p _ packet,decode_encode_transfer]
  exact transfer_rep H refs dim room D matrices t

theorem consume_decoded_packet_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q)
    (raw : Packet q) (t : Transfer q n) (packet : PacketRep H p large raw)
    (decode : decodeTransfer n raw=some t) (D : Scatter.Matrices n) (matrices : PairRep H refs dim D) :
    PairRep (consumePacket H large p refs dim room).heap (consumePacket H large p refs dim room).value dim
      (transferValue D t) := by
  dsimp only [consumePacket,decodedTransferBits]
  rw [load_packet_value H large p raw packet,decode]
  exact transfer_rep H refs dim room D matrices t

theorem consume_packet_next {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q) :
    (consumePacket H large p refs dim room).heap.next≤H.next+2 := by
  dsimp only [consumePacket]
  exact transfer_next H refs dim room _

theorem consume_packet_words {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q) :
    (consumePacket H large p refs dim room).heap.allocatedWords≤H.allocatedWords+3*n+4 := by
  dsimp only [consumePacket]
  exact transfer_words H refs dim room _

theorem consume_packet_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q) :
    Extension H (consumePacket H large p refs dim room).heap := by
  dsimp only [consumePacket]
  exact transfer_extension H refs dim room _

theorem consume_packet_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (refs : Matrices q) (dim : Dimension q n) (room : H.next+2<2^q) :
    (consumePacket H large p refs dim room).bitOperations≤(24*n+82)*fee q := by
  have h:=transfer_cost H refs dim room (decodedTransferBits (n:=n) (loadPacket H large p).value).value
  dsimp only [consumePacket,decodedTransferBits]
  dsimp only [decodedTransferBits] at h
  rw [load_packet_cost]
  simp only [Nat.add_mul] at h ⊢
  omega

end Arena
end Ohlc
