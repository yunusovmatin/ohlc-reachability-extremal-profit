import Ohlc.ArenaPacketStage

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

def emitConsume {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n) : Action q (Matrices q) :=
  let encoded := transferPacketBits large dim t
  let stage := packetStage H large encoded.value (by omega)
  let result := consumePacket stage.result.heap large stage.result.value refs dim (by rw [stage.next_eq]; omega)
  ⟨result.value,result.heap,encoded.bitOperations+stage.result.bitOperations+result.bitOperations+4*fee q⟩

theorem emit_consume_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n)
    (D : Scatter.Matrices n) (rep : PairRep H refs dim D) :
    PairRep (emitConsume H large refs dim room t).heap (emitConsume H large refs dim room t).value dim (transferValue D t) := by
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have r : PairRep stage.result.heap refs dim D :=
    ⟨matrix_rep_extension stage.extended refs.zero dim D.zero rep.zero,
      matrix_rep_extension stage.extended refs.one dim D.one rep.one⟩
  dsimp only [emitConsume]
  exact consume_decoded_packet_rep stage.result.heap large stage.result.value refs dim
    (by rw [stage.next_eq]; omega) (transferPacketBits large dim t).value t stage.represented
    (decode_encode_transfer (by omega) dim t) D r

theorem emit_consume_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n) :
    Extension H (emitConsume H large refs dim room t).heap := by
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have h := consume_packet_extension stage.result.heap large stage.result.value refs dim
    (show stage.result.heap.next+2<2^q by rw [stage.next_eq]; omega)
  exact extension_trans stage.extended h

theorem emit_consume_next {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n) :
    (emitConsume H large refs dim room t).heap.next≤H.next+3 := by
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have h := consume_packet_next stage.result.heap large stage.result.value refs dim
    (show stage.result.heap.next+2<2^q by rw [stage.next_eq]; omega)
  have next:=stage.next_eq
  exact Nat.le_trans h (by omega)

theorem emit_consume_words {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n) :
    (emitConsume H large refs dim room t).heap.allocatedWords≤H.allocatedWords+3*n+12 := by
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have h := consume_packet_words stage.result.heap large stage.result.value refs dim
    (show stage.result.heap.next+2<2^q by rw [stage.next_eq]; omega)
  have words:=stage.words_eq
  exact Nat.le_trans h (by omega)

theorem emit_consume_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (t : Transfer q n) :
    (emitConsume H large refs dim room t).bitOperations≤(24*n+125)*fee q := by
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have cc := consume_packet_cost stage.result.heap large stage.result.value refs dim
    (show stage.result.heap.next+2<2^q by rw [stage.next_eq]; omega)
  have pc:=stage.charge
  change (transferPacketBits large dim t).bitOperations+stage.result.bitOperations+
    (consumePacket stage.result.heap large stage.result.value refs dim _).bitOperations+4*fee q≤_
  dsimp only [transferPacketBits]
  simp only [Nat.add_mul] at cc ⊢
  omega

/-- Actual stored read and charged compile, followed by write/read/consume.
    The code-fields premise is about the value just read, not an uncharged code compiler. -/
def storedEdge (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
    (room : H.next+3<2^(globalWidth I b)) : Action (globalWidth I b) (Matrices (globalWidth I b) × Word (globalWidth I b)) :=
  let read := readCodeNode H (global_large I b) ptr
  let command := compileBits I b fit C c pad neg vs agree read.value.1 fields
  let result := emitConsume H (global_large I b) refs dim room command.value
  ⟨(result.value,read.value.2),result.heap,read.bitOperations+command.bitOperations+result.bitOperations+8*fee (globalWidth I b)⟩

theorem pair_rep_exists_iff {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (D : Scatter.Matrices n) :
    (∃out : Scatter.Matrices n,PairRep H p dim out ∧ out=D) ↔ PairRep H p dim D := by
  constructor
  · intro ⟨out,rep,eq⟩; cases eq; exact rep
  · intro rep; exact ⟨D,rep,rfl⟩

theorem stored_edge_tail (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
    (room : H.next+3<2^(globalWidth I b)) :
    (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).value.2=
      (readCodeNode H (global_large I b) ptr).value.2 := rfl

theorem stored_edge_cost (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
    (room : H.next+3<2^(globalWidth I b)) :
    (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).bitOperations≤
      (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).bitOperations+
      (24*vs.length+158)*fee (globalWidth I b) := by
  have cost := emit_consume_cost H (global_large I b) refs dim room
    (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value
  dsimp only [storedEdge]
  rw [read_node_cost]
  simp only [Nat.add_mul] at cost ⊢
  omega


end Arena
end Ohlc
