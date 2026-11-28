import Ohlc.LoopEquations

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem cursor_rep_eq {I : Instance} {b : Nat} {C : Cache I} {c : Component} (s t : Cursor I b C c)
    {n : Nat} (dim : Dimension (globalWidth I b) n) (D : Scatter.Matrices n)
    (eq : s=t) (rep : PairRep t.heap t.refs dim D) : PairRep s.heap s.refs dim D := by cases eq; exact rep

theorem cursor_codes_eq {I : Instance} {b : Nat} {C : Cache I} {c : Component} (s t : Cursor I b C c)
    (es : List Code) (eq : s=t) (rep : CodesRep t.heap (global_large I b) t.ptr es) :
    CodesRep s.heap (global_large I b) s.ptr es := by cases eq; exact rep

section Tick
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length) (s : Cursor I b C c) (positive : 0<s.remaining)
include positive

theorem tick_extension : Extension s.heap (tick I b fit C c pad neg vs agree dim s).1.heap :=
  extension_right_eq _ _ _ (congrArg Cursor.heap (tick_state I b fit C c pad neg vs agree dim s positive))
    (advance_extension I b fit C c pad neg vs agree dim s positive)

theorem tick_next : (tick I b fit C c pad neg vs agree dim s).1.heap.next≤s.heap.next+3 := by
  have eq:=congrArg Heap.next (congrArg Cursor.heap (tick_state I b fit C c pad neg vs agree dim s positive))
  exact Nat.le_trans (Nat.le_of_eq eq) (advance_next I b fit C c pad neg vs agree dim s positive)

theorem tick_words : (tick I b fit C c pad neg vs agree dim s).1.heap.allocatedWords≤s.heap.allocatedWords+3*vs.length+12 := by
  have eq:=congrArg Heap.allocatedWords (congrArg Cursor.heap (tick_state I b fit C c pad neg vs agree dim s positive))
  exact Nat.le_trans (Nat.le_of_eq eq) (advance_words I b fit C c pad neg vs agree dim s positive)

theorem tick_rep (D : Scatter.Matrices vs.length) (rep : PairRep s.heap s.refs dim D)
    (e : Code) (es : List Code) (codes : CodesRep s.heap (global_large I b) s.ptr (e::es)) :
    PairRep (tick I b fit C c pad neg vs agree dim s).1.heap (tick I b fit C c pad neg vs agree dim s).1.refs dim
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value :=
  cursor_rep_eq _ _ dim _ (tick_state I b fit C c pad neg vs agree dim s positive)
    (advance_rep I b fit C c pad neg vs agree dim s positive D rep e es codes)

theorem tick_tail (e : Code) (es : List Code) (codes : CodesRep s.heap (global_large I b) s.ptr (e::es)) :
    CodesRep (tick I b fit C c pad neg vs agree dim s).1.heap (global_large I b)
      (tick I b fit C c pad neg vs agree dim s).1.ptr es :=
  cursor_codes_eq _ _ es (tick_state I b fit C c pad neg vs agree dim s positive)
    (advance_tail I b fit C c pad neg vs agree dim s positive e es codes)

theorem iteration_cost : (tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b)≤
    26000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have step:=advance_cost I b fit C c pad neg vs agree dim s positive
  have feeBound:=global_fee_linear I b
  have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have scaled:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 160000000 one)
  rw [tick_charge I b fit C c pad neg vs agree dim s positive]
  simp only [Nat.mul_assoc] at step scaled ⊢
  omega

end Tick
end Loop
end Ohlc
