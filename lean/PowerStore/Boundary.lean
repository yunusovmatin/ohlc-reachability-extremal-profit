import PowerStore.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

def normalise (q : Nat) (neg : Bool) (w : Weight) : BitWork Weight:=
 if neg then let v:=negateBits w;⟨v.value,v.bitOperations+4*fee q⟩ else ⟨w,4*fee q⟩

theorem normalise_value (q : Nat) (neg : Bool) (w : Weight) :
 (normalise q neg w).value=if neg then negate w else w := by cases neg <;> rfl

theorem normalise_cost (q : Nat) (neg : Bool) (w : Weight) (width : wordWidth w≤q+3) :
 (normalise q neg w).bitOperations≤5*fee q := by
 have h:=padded_school q (wordWidth w) 1 (by omega) (by omega)
 cases neg <;> dsimp only [normalise,negateBits] <;> simp only [Bool.false_eq_true,if_false,if_true]
 · omega
 · change school (wordWidth w) 1+4*fee q≤_;omega

/-- Optional single-query sign boundary. Raw A2 results remain unchanged. -/
def signedNumerical (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) : Action (globalWidth I b) Weight:=
 let raw:=actualNumerical I b fit c neg
 let answer:=normalise (globalWidth I b) neg raw.value
 ⟨answer.value,raw.heap,raw.bitOperations+answer.bitOperations⟩

theorem signed_numerical_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (signedNumerical I b fit c neg).value=
 if neg then negate (Arithmetic.preparedScalar I c (Arithmetic.queryPreparation I (Preparation.buildCache I).value c true neg).value (budget I.params c))
 else Arithmetic.preparedScalar I c (Arithmetic.queryPreparation I (Preparation.buildCache I).value c true neg).value (budget I.params c) := by
 rw [signedNumerical.eq_def]
 dsimp only
 rw [normalise_value,(actual_numerical_basic I b fit c neg).1]

theorem signed_numerical_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (signedNumerical I b fit c neg).bitOperations≤30000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
 have raw:=actual_numerical_input_cost I b fit c neg
 have norm:=normalise_cost (globalWidth I b) neg (actualNumerical I b fit c neg).value (actual_scalar_width I b fit c neg)
 have fee:=Nat.mul_le_mul_left 5 (global_fee_linear I b)
 have one:=Nat.one_le_pow 6 (N I+1) (by omega)
 have kp:=quota_depth_positive I
 have prod : 1≤(N I+1)^6*ceilLog2 (I.params.K+1):=by have h:=Nat.mul_le_mul one kp;simpa only [Nat.one_mul] using h
 have scale:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 10000000000000000 prod)
 change (actualNumerical I b fit c neg).bitOperations+(normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).bitOperations≤_
 simp only [Nat.mul_assoc,Nat.mul_one] at raw norm fee scale ⊢
 omega

theorem resource_zero_is_stored_Z {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z u : Word q) (x : Word q)
 (safe : ResourceSafe H z u dim x.val) (room : H.next+resourceNodes n x.val<2^q) (zero : x.val=0) :
 (resourceCore H large dim z u x safe room).result=⟨z,H,8*fee q⟩ := by
 rw [resourceCore,if_pos zero,resource_empty_result]

theorem live_K_one_budget_zero (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
 (neg : Bool) (ready : Prepared I b H ref .markedLive neg) (one : I.params.K=1) :
 (readBudget H (global_large I b) (loadPrepared H ref (StoredPreparation.record_space I b)).value).value.val=0 := by
 rw [loaded_budget_value I b H ref .markedLive neg ready]
 simp only [budget,one,Nat.sub_self]

theorem conditional_empty_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).value=.infinity ↔
 Arithmetic.preparedScalar I c (Arithmetic.queryPreparation I (Preparation.buildCache I).value c true neg).value (budget I.params c)=.infinity := by
 rw [(actual_numerical_basic I b fit c neg).1]
end Ohlc.PowerStore
