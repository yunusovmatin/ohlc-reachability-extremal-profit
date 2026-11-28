import Ohlc.LoopCounted

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Run
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length)

def tick (s : Cursor I b C c) : Cursor I b C c × Nat :=
  if positive : 0<s.remaining then
    let moved:=advance I b fit C c pad neg vs agree dim s positive
    (moved.1,moved.2+2*fee (globalWidth I b))
  else (s,4*fee (globalWidth I b))

/-- Counted execution uses only arena cursor state. The bound is a proved input
    invariant; the executable control itself is the concrete counted function. -/
def consume (k : Nat) (s : Cursor I b C c) (_bound : k≤s.remaining) (cost : Nat) : Cursor I b C c × Nat :=
  counted (tick I b fit C c pad neg vs agree dim) (4*fee (globalWidth I b)) (8*fee (globalWidth I b)) k s cost

theorem tick_state (s : Cursor I b C c) (positive : 0<s.remaining) :
    (tick I b fit C c pad neg vs agree dim s).1=(advance I b fit C c pad neg vs agree dim s positive).1 := by
  simp only [tick,dif_pos positive]

theorem tick_charge (s : Cursor I b C c) (positive : 0<s.remaining) :
    (tick I b fit C c pad neg vs agree dim s).2=(advance I b fit C c pad neg vs agree dim s positive).2+2*fee (globalWidth I b) := by
  simp only [tick,dif_pos positive]

end Run
end Loop
end Ohlc
