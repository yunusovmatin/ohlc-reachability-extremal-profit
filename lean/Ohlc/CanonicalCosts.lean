import Ohlc.CanonicalRoot
set_option autoImplicit false
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

/-- The fixed control allowances cover bounded counters, decrements, pointer
    advancement and stack-frame field copies; they do not charge native heaps. -/
theorem bounded_cursor_operations {q : Nat} (large : 12<2^q) (n k : Nat) (small : n<2^q) (bound : k≤n) :
    natWidth k≤q ∧ natWidth (n-k)≤q ∧
    school (natWidth n) (natWidth 1)≤fee q ∧
    school (natWidth k) (natWidth n)≤fee q := by
  have pos : 1≤q := by cases q with | zero=>simp at large | succ n=>omega
  exact ⟨nat_width_of_magnitude k q pos (by omega),nat_width_of_magnitude (n-k) q pos (by omega),
    nat_school_fee large n 1 small (by omega),nat_school_fee large k n (by omega) small⟩

theorem encoded_record_copy {q : Nat} (positive : 1≤q) :
    8*q+4≤12*fee q := by
  have base : q+3≤(q+3)^2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<q+3 by omega) (show 1≤2 by decide)
  have sq : q≤(q+3)^2 := by omega
  dsimp only [fee]; omega

theorem complete_encoding_footprint (I : Instance) (b : Nat) (fit : InputFits I b) :
    (executeCanonical I b fit).heap.allocatedWords*(globalWidth I b)≤114720*(N I+1)^2*(combinedWidth I b) := by
  have w:=(canonicalRun I b fit).words_le
  have q:=global_width_linear I b
  have prod:=Nat.mul_le_mul w q
  have norm : (1434*(N I+1)^2)*(80*combinedWidth I b)=114720*(N I+1)^2*combinedWidth I b := by
    calc
      _=(1434*80)*(N I+1)^2*combinedWidth I b := by ac_rfl
      _=_ := rfl
  rw [norm] at prod
  exact prod

end CanonicalArena
end Ohlc
