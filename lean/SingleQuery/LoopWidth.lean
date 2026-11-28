import SingleQuery.MeasuredTick
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical StoredNodes StoredPreparation GuardedVerifier CompleteVerifier

/-- Count only the extra configurations explicitly executed in the instrumented
    outer tick. The original stored consumer and original counter are retained. -/
def measuredTicks (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool) :
    Nat → StoredPreparation.State I b c → Nat → Nat → (StoredPreparation.State I b c × Nat) × Nat
  | 0,s,prior,width => ((s,prior+4*fee (globalWidth I b)),width)
  | k+1,s,prior,width =>
    let t := tickWithMeasuredWidth I b fit n dim c pad neg s
    measuredTicks I b fit n dim c pad neg k t.1.1
      (prior+t.1.2+8*fee (globalWidth I b)) (width+t.2)

theorem measured_ticks_value (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (k : Nat) (s : StoredPreparation.State I b c) (prior width : Nat) :
    (measuredTicks I b fit n dim c pad neg k s prior width).1=
      StoredPreparation.run I b fit n dim c pad neg k s prior := by
  induction k generalizing s prior width with
  | zero => exact (run_zero I b fit n dim c pad neg s prior).symm
  | succ k ih =>
    rw [measuredTicks,run_succ,ih]
    rw [tick_width_value]

theorem tick_width_exact_charge (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (s : StoredPreparation.State I b c) :
    (tickWithMeasuredWidth I b fit n dim c pad neg s).2=(configuration I b).bitOperations := by
  unfold tickWithMeasuredWidth
  dsimp only
  split <;> rfl

theorem measured_ticks_extra (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (k : Nat) (s : StoredPreparation.State I b c) (prior width : Nat) :
    (measuredTicks I b fit n dim c pad neg k s prior width).2=
      width+k*(configuration I b).bitOperations := by
  induction k generalizing s prior width with
  | zero => simp only [measuredTicks,Nat.zero_mul,Nat.add_zero]
  | succ k ih =>
    rw [measuredTicks,ih,tick_width_exact_charge,Nat.succ_mul]
    ac_rfl

end Ohlc.SingleQuery

