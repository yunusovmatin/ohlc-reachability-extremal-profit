import SingleQuery.Branches
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier Continuation

/-- A value-equivalent charged replacement for one executable use of globalWidth. -/
theorem width_replacement (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := configuration I b
    r.value=globalWidth I b ∧ r.bitOperations≤52428800*(scale I b x)^3 := by
  dsimp only
  refine ⟨configuration_value I b,?_⟩
  let s := scale I b x
  have cnt : 2*(N I+1)+8*(globalWidth I b+1)+48≤100*s := by
    unfold s scale
    omega
  have size : globalWidth I b+1≤parserWidth (globalWidth I b+1) := by unfold parserWidth;omega
  have feeW : fee (globalWidth I b+1)≤fee (parserWidth (globalWidth I b+1)) := by
    unfold fee
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have cost := Nat.mul_le_mul cnt (Nat.le_trans feeW (scale_fee I b x))
  change _≤(100*s)*(524288*s^2) at cost
  rw [Nat.mul_mul_mul_comm,←Nat.pow_succ'] at cost
  exact Nat.le_trans (configuration_cost I b) cost

end Ohlc.SingleQuery


