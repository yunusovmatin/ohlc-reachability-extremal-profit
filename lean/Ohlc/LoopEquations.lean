import Ohlc.LoopInterpreter

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Run
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length)

theorem consume_zero_state (s : Cursor I b C c) (bound : 0≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim 0 s bound cost).1=s :=
  counted_zero_state _ _ _ _ _

theorem consume_zero_cost (s : Cursor I b C c) (bound : 0≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim 0 s bound cost).2=cost+4*fee (globalWidth I b) :=
  counted_zero_cost _ _ _ _ _

theorem tick_remaining (s : Cursor I b C c) (positive : 0<s.remaining) :
    (tick I b fit C c pad neg vs agree dim s).1.remaining=s.remaining-1 := by
  have eq:=congrArg Cursor.remaining (tick_state I b fit C c pad neg vs agree dim s positive)
  exact eq.trans (advance_remaining I b fit C c pad neg vs agree dim s positive)

theorem consume_succ_state (k : Nat) (s : Cursor I b C c) (bound : k+1≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim (k+1) s bound cost).1=
    (consume I b fit C c pad neg vs agree dim k (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))).1 :=
  counted_succ_state _ _ _ _ _ _

theorem consume_succ_cost (k : Nat) (s : Cursor I b C c) (bound : k+1≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim (k+1) s bound cost).2=
    (consume I b fit C c pad neg vs agree dim k (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))).2 :=
  counted_succ_cost _ _ _ _ _ _

end Run
end Loop
end Ohlc
