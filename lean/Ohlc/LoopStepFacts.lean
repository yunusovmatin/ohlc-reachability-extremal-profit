import Ohlc.LoopStepProjection

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem extension_right_eq {q : Nat} (H J K : Heap q) (eq : J=K) (ext : Extension H K) : Extension H J := by
  cases eq; exact ext

theorem codes_head {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) (e : Code) (es : List Code)
    (rep : CodesRep H large p (e::es)) :
    (readCodeNode H large p).value.1=e ∧ CodesRep H large (readCodeNode H large p).value.2 es := by
  cases rep with
  | cons p tail packet e es node deq rest =>
    rw [read_node_value H large p packet tail node]
    exact ⟨deq,rest⟩

theorem codes_nil {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (rep : CodesRep H large p []) : p=zeroWord q := by cases rep; rfl

section Step
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
  (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
  (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
  (room : H.next+3<2^(globalWidth I b))

theorem step_extension : Extension H (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap := by
  have ext := emit_consume_extension H (global_large I b) refs dim room
    (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value
  exact extension_right_eq _ _ _
    (step_heap_projection I b fit C c pad neg vs agree H refs dim ptr fields room) ext

theorem step_next : (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap.next≤H.next+3 := by
  have eq := congrArg Heap.next (step_heap_projection I b fit C c pad neg vs agree H refs dim ptr fields room)
  have bound := emit_consume_next H (global_large I b) refs dim room
    (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value
  exact Nat.le_trans (Nat.le_of_eq eq) bound

theorem step_words : (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap.allocatedWords≤
    H.allocatedWords+3*vs.length+12 := by
  have eq := congrArg Heap.allocatedWords (step_heap_projection I b fit C c pad neg vs agree H refs dim ptr fields room)
  have bound := emit_consume_words H (global_large I b) refs dim room
    (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value
  exact Nat.le_trans (Nat.le_of_eq eq) bound

theorem step_tail_rep (e : Code) (es : List Code) (codes : CodesRep H (global_large I b) ptr (e::es)) :
    CodesRep (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap (global_large I b)
      (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).value.2 es := by
  have tail:= (codes_head H (global_large I b) ptr e es codes).2
  have extended:=codes_rep_extension (step_extension I b fit C c pad neg vs agree H refs dim ptr fields room)
    (global_large I b) _ es tail
  rw [stored_edge_tail I b fit C c pad neg vs agree H refs dim ptr fields room]
  exact extended

end Step
end Loop
end Ohlc
