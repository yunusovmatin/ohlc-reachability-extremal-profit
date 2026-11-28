import Ohlc.ClosureCost

set_option autoImplicit false
namespace Ohlc
namespace Efficient
open Weighted Tropical

theorem zero_array_agrees (I : Instance) (c : Component) (pad neg : Bool) :
    zero I c pad neg=tabulate (Bridge.zero I c pad neg) := by
  rw [← tabulate_entries (zero I c pad neg),zero_agrees]

theorem max_zero_array_agrees (I : Instance) (c : Component) (pad : Bool) :
    maxZero I c pad=tabulate (Bridge.maxZero I c pad) := by
  rw [← tabulate_entries (maxZero I c pad),max_zero_agrees]

def minimum (I : Instance) (c : Component) (pad : Bool) (t : Nat) : Dense (Bridge.vertices I).length :=
  exactResourceMinimum (zero I c pad false) (tabulate (Bridge.unit I c pad false)) t

def maximum (I : Instance) (c : Component) (pad : Bool) (t : Nat) : Dense (Bridge.vertices I).length :=
  exactResourceMaximum (maxZero I c pad) (tabulate (Bridge.maxAdjacency I c pad 1)) t

theorem minimum_agrees (I : Instance) (c : Component) (pad : Bool) (t : Nat) :
    minimum I c pad t=Bridge.minimum I c pad t := by
  simp only [minimum,Bridge.minimum,zero_array_agrees]

theorem maximum_agrees (I : Instance) (c : Component) (pad : Bool) (t : Nat) :
    maximum I c pad t=Bridge.maximum I c pad t := by
  simp only [maximum,Bridge.maximum,max_zero_array_agrees]

theorem efficient_bridge (I : Instance) (c : Component) (pad : Bool) (t : Nat) (i j : Bridge.Index I) :
    Represents (entries (minimum I c pad t) i j) (Bridge.Support I c pad i j t) ∧
    RepresentsMaximum (entries (maximum I c pad t) i j) (Bridge.Support I c pad i j t) ∧
    (entries (minimum I c pad t) i j=.infinity ↔ ¬ ∃ w, Bridge.Support I c pad i j t w) ∧
    (entries (maximum I c pad t) i j=.infinity ↔ ¬ ∃ w, Bridge.Support I c pad i j t w) := by
  rw [minimum_agrees,maximum_agrees]
  exact Bridge.corrected_bridge I c pad t i j

end Efficient
end Ohlc
