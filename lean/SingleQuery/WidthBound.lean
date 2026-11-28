import SingleQuery.LoopWidth
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical StoredNodes StoredPreparation GuardedVerifier CompleteVerifier

theorem measured_tick_width_bound (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (k : Nat) (s : StoredPreparation.State I b c)
    (prior : Nat) (fuel : k≤1401*(N I+1)^3) :
    (measuredTicks I b fit n dim c pad neg k s prior 0).2≤
      73452748800*(scale I b x)^6 := by
  rw [measured_ticks_extra,Nat.zero_add]
  have inc : N I+1≤scale I b x := by unfold scale;omega
  have kBound := Nat.le_trans fuel (Nat.mul_le_mul_left 1401 (Nat.pow_le_pow_left inc 3))
  have r := Nat.mul_le_mul kBound (width_replacement I b x).2
  rw [Nat.mul_mul_mul_comm,←Nat.pow_add] at r
  exact r

end Ohlc.SingleQuery

