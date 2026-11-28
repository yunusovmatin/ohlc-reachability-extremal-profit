import Ohlc.LoopTickFacts

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Run
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length)

theorem consume_remaining (k : Nat) (s : Cursor I b C c) (bound : k≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim k s bound cost).1.remaining=s.remaining-k := by
  induction k generalizing s cost with
  | zero => exact congrArg Cursor.remaining (consume_zero_state I b fit C c pad neg vs agree dim s bound cost)
  | succ k ih =>
    have eq:=congrArg Cursor.remaining (consume_succ_state I b fit C c pad neg vs agree dim k s bound cost)
    have later:=ih (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))
    have rem:=tick_remaining I b fit C c pad neg vs agree dim s (show 0<s.remaining by omega)
    omega

theorem consume_extension (k : Nat) (s : Cursor I b C c) (bound : k≤s.remaining) (cost : Nat) :
    Extension s.heap (consume I b fit C c pad neg vs agree dim k s bound cost).1.heap := by
  induction k generalizing s cost with
  | zero => exact extension_right_eq _ _ _ (congrArg Cursor.heap (consume_zero_state I b fit C c pad neg vs agree dim s bound cost)) (extension_refl s.heap)
  | succ k ih =>
    have eq:=congrArg Cursor.heap (consume_succ_state I b fit C c pad neg vs agree dim k s bound cost)
    have later:=ih (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))
    exact extension_right_eq _ _ _ eq (extension_trans (tick_extension I b fit C c pad neg vs agree dim s (by omega)) later)

theorem consume_next (k : Nat) (s : Cursor I b C c) (bound : k≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim k s bound cost).1.heap.next≤s.heap.next+3*k := by
  induction k generalizing s cost with
  | zero => exact Nat.le_of_eq (congrArg Heap.next (congrArg Cursor.heap (consume_zero_state I b fit C c pad neg vs agree dim s bound cost)))
  | succ k ih =>
    have eq:=congrArg Heap.next (congrArg Cursor.heap (consume_succ_state I b fit C c pad neg vs agree dim k s bound cost))
    have later:=ih (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))
    have moved:=tick_next I b fit C c pad neg vs agree dim s (show 0<s.remaining by omega)
    simp only [Nat.mul_add]
    omega

theorem consume_words (k : Nat) (s : Cursor I b C c) (bound : k≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim k s bound cost).1.heap.allocatedWords≤
      s.heap.allocatedWords+k*(3*vs.length+12) := by
  induction k generalizing s cost with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using Nat.le_of_eq (congrArg Heap.allocatedWords (congrArg Cursor.heap (consume_zero_state I b fit C c pad neg vs agree dim s bound cost)))
  | succ k ih =>
    have eq:=congrArg Heap.allocatedWords (congrArg Cursor.heap (consume_succ_state I b fit C c pad neg vs agree dim k s bound cost))
    have later:=ih (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))
    have moved:=tick_words I b fit C c pad neg vs agree dim s (show 0<s.remaining by omega)
    simp only [Nat.add_mul]
    omega

theorem consume_cost (k : Nat) (s : Cursor I b C c) (bound : k≤s.remaining) (cost : Nat) :
    (consume I b fit C c pad neg vs agree dim k s bound cost).2≤
      cost+k*(26000000000*(N I+1)^2*(combinedWidth I b)^2)+4*fee (globalWidth I b) := by
  induction k generalizing s cost with
  | zero => simpa only [Nat.zero_mul,Nat.add_zero] using Nat.le_of_eq (consume_zero_cost I b fit C c pad neg vs agree dim s bound cost)
  | succ k ih =>
    have eq:=consume_succ_cost I b fit C c pad neg vs agree dim k s bound cost
    have later:=ih (tick I b fit C c pad neg vs agree dim s).1
      (by rw [tick_remaining I b fit C c pad neg vs agree dim s (by omega)]; omega)
      (cost+(tick I b fit C c pad neg vs agree dim s).2+8*fee (globalWidth I b))
    have step:=iteration_cost I b fit C c pad neg vs agree dim s (show 0<s.remaining by omega)
    simp only [Nat.add_mul]
    omega

end Run
end Loop
end Ohlc
