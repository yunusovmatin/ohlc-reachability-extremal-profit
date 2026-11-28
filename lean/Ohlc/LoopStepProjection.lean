import Ohlc.ArenaDecode

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem pair_target_eq {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (D E : Scatter.Matrices n) (rep : PairRep H p dim D) (eq : D=E) : PairRep H p dim E := by
  cases eq; exact rep

theorem pair_inputs_eq {q n : Nat} (H J : Heap q) (p r : Matrices q) (dim : Dimension q n)
    (D : Scatter.Matrices n) (eqH : H=J) (eqR : p=r) (rep : PairRep J r dim D) : PairRep H p dim D := by
  cases eqH; cases eqR; exact rep

theorem action_value_eq {q : Nat} {α : Type} (a d : Action q α) (eq : a=d) : a.value=d.value :=
  congrArg (@Action.value q α) eq

theorem tuple_first_eq {α β : Type} (p : α × β) (x : α) (y : β) (eq : p=(x,y)) : p.1=x :=
  congrArg Prod.fst eq

section Step
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
  (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
  (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
  (room : H.next+3<2^(globalWidth I b))

theorem step_heap_projection :
    (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap=
      (emitConsume H (global_large I b) refs dim room
        (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value).heap :=
  congrArg (fun a => a.heap) (storedEdge.eq_1 I b fit C c pad neg vs agree H refs dim ptr fields room)

theorem step_refs_projection :
    (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).value.1=
      (emitConsume H (global_large I b) refs dim room
        (compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields).value).value :=
  tuple_first_eq _ _ _ (action_value_eq _ _
    (storedEdge.eq_1 I b fit C c pad neg vs agree H refs dim ptr fields room))

theorem step_representation (D : Scatter.Matrices vs.length) (rep : PairRep H refs dim D) :
    PairRep (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap
      (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).value.1 dim
      (GraphBit.scatterStep I b C c pad neg vs agree D (readCodeNode H (global_large I b) ptr).value.1).value := by
  let command := compileBits I b fit C c pad neg vs agree (readCodeNode H (global_large I b) ptr).value.1 fields
  let output := emitConsume H (global_large I b) refs dim room command.value
  have basic : PairRep output.heap output.value dim (transferValue D command.value) :=
    emit_consume_rep H (global_large I b) refs dim room command.value D rep
  have sem := compile_bits_scatter_value I b fit C c pad neg vs agree
    (readCodeNode H (global_large I b) ptr).value.1 fields D
  have exactOutput := pair_target_eq output.heap output.value dim _ _ basic sem
  exact pair_inputs_eq _ _ _ _ dim _
    (step_heap_projection I b fit C c pad neg vs agree H refs dim ptr fields room)
    (step_refs_projection I b fit C c pad neg vs agree H refs dim ptr fields room) exactOutput

end Step
end Loop
end Ohlc
