import StoredPreparation.Apply

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena
attribute [local irreducible] compilePacket checked

/-- n is the stored scalar dimension. Packet decoding (16 fees) is explicit;
    emitConsume performs real packet allocation/read and the preserved kernel.
    No typed cache, native vertex list or decoded Code is a runtime input. -/
def consume (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    Action (globalWidth I b) (Storage.Matrices (globalWidth I b) × Word (globalWidth I b)) :=
  applyCompiled H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

def instruction (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (n : Nat) (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    Transfer (globalWidth I b) n :=
  (decodedTransferBits (n:=n) (compilePacket I b fit H header ptr c pad neg ready).value.packet).value

section Step
variable (I : Instance) (b : Nat) (fit : InputFits I b)
  (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
  (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
  (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
  (room : H.next+3<2^(globalWidth I b))

theorem consume_heap_projection :
    (consume I b fit H header ptr refs n dim c pad neg ready room).heap=
      (emitConsume H (global_large I b) refs dim room (instruction I b fit H header ptr n c pad neg ready)).heap :=
  apply_heap H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_refs_projection :
    (consume I b fit H header ptr refs n dim c pad neg ready room).value.1=
      (emitConsume H (global_large I b) refs dim room (instruction I b fit H header ptr n c pad neg ready)).value :=
  apply_refs H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_next_pointer :
    (consume I b fit H header ptr refs n dim c pad neg ready room).value.2=
      (compilePacket I b fit H header ptr c pad neg ready).value.next :=
  apply_next H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_extension :
    Extension H (consume I b fit H header ptr refs n dim c pad neg ready room).heap :=
  apply_extension H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_next_bound :
    (consume I b fit H header ptr refs n dim c pad neg ready room).heap.next≤H.next+3 :=
  apply_next_bound H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_words :
    (consume I b fit H header ptr refs n dim c pad neg ready room).heap.allocatedWords≤H.allocatedWords+3*n+12 :=
  apply_words H (global_large I b) refs dim room (compilePacket I b fit H header ptr c pad neg ready)

theorem consume_tail (e : Code) (es : List Code) (codes : CodesRep H (global_large I b) ptr (e::es)) :
    CodesRep (consume I b fit H header ptr refs n dim c pad neg ready room).heap (global_large I b)
      (consume I b fit H header ptr refs n dim c pad neg ready room).value.2 es := by
  have tail:=(Loop.codes_head H (global_large I b) ptr e es codes).2
  have ext:=consume_extension I b fit H header ptr refs n dim c pad neg ready room
  have saved:=codes_rep_extension ext (global_large I b) _ _ tail
  rw [consume_next_pointer,compile_next]
  exact saved

end Step

theorem instruction_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (e : Code) (es : List Code) (codes : CodesRep H (global_large I b) ptr (e::es))
    (fields : CodeFields I e) (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    instruction I b fit H header ptr (Bridge.vertices I).length c pad neg ready=
      (Arena.compileBits I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields).value := by
  unfold instruction
  rw [compile_exact I b fit H header ptr c pad neg ready e es codes fields dim]
  dsimp only [decodedTransferBits,transferPacketBits]
  rw [decode_encode_transfer]
  rfl

theorem consume_matrix (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (c : Component) (pad neg : Bool)
    (ready : Ready I b H header ptr c) (room : H.next+3<2^(globalWidth I b))
    (e : Code) (es : List Code) (codes : CodesRep H (global_large I b) ptr (e::es))
    (fields : CodeFields I e) (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (D : Scatter.Matrices (Bridge.vertices I).length) (rep : PairRep H refs dim D) :
    PairRep (consume I b fit H header ptr refs (Bridge.vertices I).length dim c pad neg ready room).heap
      (consume I b fit H header ptr refs (Bridge.vertices I).length dim c pad neg ready room).value.1 dim
      (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value := by
  let t:=instruction I b fit H header ptr (Bridge.vertices I).length c pad neg ready
  let out:=emitConsume H (global_large I b) refs dim room t
  have basic : PairRep out.heap out.value dim (transferValue D t):=emit_consume_rep H (global_large I b) refs dim room t D rep
  have exactCommand:=instruction_exact I b fit H header ptr c pad neg ready e es codes fields dim
  have sem : transferValue D t=(GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value := by
    dsimp only [t]
    rw [exactCommand]
    exact compile_bits_scatter_value I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields D
  have output:=Loop.pair_target_eq out.heap out.value dim _ _ basic sem
  exact Loop.pair_inputs_eq _ _ _ _ dim _
    (consume_heap_projection I b fit H header ptr refs (Bridge.vertices I).length dim c pad neg ready room)
    (consume_refs_projection I b fit H header ptr refs (Bridge.vertices I).length dim c pad neg ready room) output

end StoredPreparation
end Ohlc
