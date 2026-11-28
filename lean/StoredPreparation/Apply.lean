import StoredPreparation.Costs

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- The concrete packet/update half of the mandatory consumer. The fixed-width
    command is produced by compilePacket in the exported consumer, never by an
    assumed typed compiler. All existing kernel operations are reused. -/
def applyCompiled {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Storage.Matrices q)
    (dim : Dimension q n) (room : H.next+3<2^q) (command : BitWork (Compiled q)) :
    Action q (Storage.Matrices q × Word q) :=
  let decoded:=decodedTransferBits (n:=n) command.value.packet
  let result:=emitConsume H large refs dim room decoded.value
  ⟨(result.value,command.value.next),result.heap,
    command.bitOperations+decoded.bitOperations+result.bitOperations+16*fee q⟩

section Apply
variable {q n : Nat} (H : Heap q) (large : 12<2^q) (refs : Storage.Matrices q)
  (dim : Dimension q n) (room : H.next+3<2^q) (command : BitWork (Compiled q))

theorem apply_heap : (applyCompiled H large refs dim room command).heap=
    (emitConsume H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value).heap := rfl

theorem apply_refs : (applyCompiled H large refs dim room command).value.1=
    (emitConsume H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value).value := rfl

theorem apply_next : (applyCompiled H large refs dim room command).value.2=command.value.next := rfl

theorem apply_extension : Extension H (applyCompiled H large refs dim room command).heap :=
  emit_consume_extension H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value

theorem apply_next_bound : (applyCompiled H large refs dim room command).heap.next≤H.next+3 :=
  emit_consume_next H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value

theorem apply_words : (applyCompiled H large refs dim room command).heap.allocatedWords≤H.allocatedWords+3*n+12 :=
  emit_consume_words H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value

theorem apply_cost : (applyCompiled H large refs dim room command).bitOperations≤command.bitOperations+(24*n+157)*fee q := by
  have bound:=emit_consume_cost H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value
  change command.bitOperations+16*fee q+_+16*fee q≤_
  simp only [Nat.add_mul] at bound ⊢
  omega

theorem apply_matrix (D : Scatter.Matrices n) (rep : PairRep H refs dim D) :
    PairRep (applyCompiled H large refs dim room command).heap
      (applyCompiled H large refs dim room command).value.1 dim
      (transferValue D (decodedTransferBits (n:=n) command.value.packet).value) :=
  emit_consume_rep H large refs dim room (decodedTransferBits (n:=n) command.value.packet).value D rep

end Apply
end StoredPreparation
end Ohlc
