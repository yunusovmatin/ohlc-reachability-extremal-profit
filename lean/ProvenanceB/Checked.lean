import ProvenanceB.Consumer
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenanceB
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- One candidate, including rejected candidates. The only source of edge
semantics is the preserved stored checker/endpoint compiler. The Code owner is
the original candidate-node pointer, not a decoded native Code argument. -/
def consume (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) :
 Action (globalWidth I b) ((Storage.Matrices (globalWidth I b)×Storage.Matrices (globalWidth I b))×Word (globalWidth I b)) :=
 let command:=StoredPreparation.compilePacket I b fit H header ptr c pad neg ready
 let decoded:=decodedTransferBits (n:=n) command.value.packet
 let moved:=attach H (global_large I b) refs owners dim room ptr decoded.value
 ⟨(moved.value,command.value.next),moved.heap,
  command.bitOperations+decoded.bitOperations+moved.bitOperations+16*fee (globalWidth I b)⟩

theorem consume_extension (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) : Extension H (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap :=
 attach_extension H (global_large I b) refs owners dim room ptr _

theorem consume_next (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) :
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap.next≤H.next+5 :=
 attach_next H (global_large I b) refs owners dim room ptr _

theorem consume_words (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) :
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap.allocatedWords≤H.allocatedWords+6*n+16 :=
 attach_words H (global_large I b) refs owners dim room ptr _

theorem consume_tail (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) (e : Code) (es : List Code)
 (codes : CodesRep H (global_large I b) ptr (e::es)) :
 CodesRep (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap (global_large I b)
  (consume I b fit H header ptr refs owners n dim c pad neg ready room).value.2 es := by
 have tail:=(Loop.codes_head H (global_large I b) ptr e es codes).2
 have ext:=consume_extension I b fit H header ptr refs owners n dim c pad neg ready room
 have saved:=codes_rep_extension ext (global_large I b) _ _ tail
 change CodesRep _ _ (StoredPreparation.compilePacket I b fit H header ptr c pad neg ready).value.next es
 rw [StoredPreparation.compile_next]
 exact saved

theorem consume_cost (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (size : n≤32*(N I+1)^2) (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) :
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).bitOperations≤
  35000000000000*(N I+1)^2*(combinedWidth I b)^2 := by
 have compiled:=StoredPreparation.compile_cost I b fit H header ptr c pad neg ready
 have step:=attach_cost H (global_large I b) refs owners dim room ptr
  (decodedTransferBits (n:=n) (StoredPreparation.compilePacket I b fit H header ptr c pad neg ready).value.packet).value
 have a : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
 have factor : 48*n+233≤1769*(N I+1)^2:=by omega
 have scaled:=Nat.mul_le_mul factor (global_fee_linear I b)
 have norm : (1769*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=28304000000*(N I+1)^2*(combinedWidth I b)^2:=by
  calc
   _=(1769*16000000)*(N I+1)^2*(combinedWidth I b)^2:=by ac_rfl
   _=_:=rfl
 rw [norm] at scaled
 unfold consume
 change _+16*fee (globalWidth I b)+_+16*fee (globalWidth I b)≤_
 simp only [Nat.add_mul,Nat.mul_assoc] at compiled step scaled ⊢
 omega

theorem consume_matrix (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b))
 (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
 (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) (e : Code) (es : List Code)
 (codes : CodesRep H (global_large I b) ptr (e::es)) (fields : CodeFields I e)
 (D P : Scatter.Matrices (Bridge.vertices I).length)
 (num : PairRep H refs dim D) (own : PairRep H owners dim P) :
 PairRep (consume I b fit H header ptr refs owners _ dim c pad neg ready room).heap
  (consume I b fit H header ptr refs owners _ dim c pad neg ready room).value.1.1 dim
  (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value := by
 have got:=(attach_rep H (global_large I b) refs owners dim room ptr
  (StoredPreparation.instruction I b fit H header ptr (Bridge.vertices I).length c pad neg ready) D P num own).1
 have eq:=StoredPreparation.instruction_exact I b fit H header ptr c pad neg ready e es codes fields dim
 have sem : transferValue D (StoredPreparation.instruction I b fit H header ptr (Bridge.vertices I).length c pad neg ready)=
   (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value:=by
  rw [eq];exact compile_bits_scatter_value I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields D
 rw [sem] at got
 exact got

/-- This is a LOCAL kernel contract, with explicit represented-heap inputs.
 It is not the input-only efficient leaf producer demanded by Gate 1. -/
theorem local_candidate_consumer_root (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
 (refs owners : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
 (size : n≤32*(N I+1)^2) (c : Component) (pad neg : Bool) (ready : StoredPreparation.Ready I b H header ptr c)
 (room : H.next+5<2^(globalWidth I b)) :
 Extension H (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap ∧
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap.next≤H.next+5 ∧
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).heap.allocatedWords≤H.allocatedWords+6*n+16 ∧
 (consume I b fit H header ptr refs owners n dim c pad neg ready room).bitOperations≤
 35000000000000*(N I+1)^2*(combinedWidth I b)^2 :=
 ⟨consume_extension I b fit H header ptr refs owners n dim c pad neg ready room,
 consume_next I b fit H header ptr refs owners n dim c pad neg ready room,
 consume_words I b fit H header ptr refs owners n dim c pad neg ready room,
 consume_cost I b fit H header ptr refs owners n dim size c pad neg ready room⟩
end Ohlc.ProvenanceB
