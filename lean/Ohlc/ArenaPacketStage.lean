import Ohlc.ArenaPackets

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

/-- Proved output contract of the executable packet allocator. -/
structure PacketStage {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) where
  result : Action q (Word q)
  represented : PacketRep result.heap result.value large p
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+8
  charge : result.bitOperations≤23*fee q

def packetStage {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    PacketStage H large p :=
  ⟨storePacket H large p room,store_packet_rep H large p room,store_packet_extension H large p room,
    store_packet_next H large p room,store_packet_words H large p room,store_packet_cost H large p room⟩

theorem packet_stage_exact {q : Nat} (H : Heap q) (large : 12<2^q) (p : Packet q) (room : H.next+1<2^q) :
    (packetStage H large p room).result=storePacket H large p room := rfl

attribute [irreducible] packetStage

end Arena
end Ohlc
