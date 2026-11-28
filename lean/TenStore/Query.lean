import TenStore.Scalar
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

theorem query_scalar_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).heap.next+1<2^(globalWidth I b) := by
 have next:=actual_numerical_next I b fit c neg
 have rise:=raise_degree (show 0<N I+1 by omega) 11000 4 6 (by decide)
 have scaled:=Nat.mul_le_mul_right (ceilLog2 (I.params.K+1)+1) rise
 have oneA:=Nat.one_le_pow 6 (N I+1) (by omega)
 have kp : 1≤ceilLog2 (I.params.K+1)+1:=by omega
 have one : 1≤(N I+1)^6*(ceilLog2 (I.params.K+1)+1):=Nat.mul_le_mul oneA kp
 have cap:=numerical_word_capacity I b
 have le:=Nat.mul_le_mul_right ((N I+1)^6*(ceilLog2 (I.params.K+1)+1)) (show 11001≤400000 by decide)
 simp only [Nat.mul_assoc] at next cap scaled le ⊢
 omega

attribute [local irreducible] numericalPrepared storeScalar

def fullQuery (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) : Action (globalWidth I b) (Word (globalWidth I b)) :=
 let prep:=StoredPreparation.prepare I b fit c true neg
 let ready : Prepared I b prep.heap prep.value c neg:=prepare_rep I b fit c true neg
 let raw:=numericalPrepared I b fit prep.heap prep.value c neg ready (by
  rw [loaded_count I b prep.heap prep.value c neg ready,loaded_budget_value I b prep.heap prep.value c neg ready]
  exact Nat.lt_of_le_of_lt (total_nodes_bound I b fit c neg (budget I.params c) (budget_le_quota I.params c)) (total_address_capacity I b))
 let norm:=normalise (globalWidth I b) neg raw.value
 let stored:=storeScalar raw.heap (global_large I b) norm.value
  (normalise_fits neg raw.value (raw_scalar_fits I b fit c neg)) (query_scalar_room I b fit c neg)
 ⟨stored.value,stored.heap,prep.bitOperations+raw.bitOperations+norm.bitOperations+stored.bitOperations+32*fee (globalWidth I b)⟩

theorem full_query_formula (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 fullQuery I b fit c neg=
 let prep:=StoredPreparation.prepare I b fit c true neg
 let raw:=actualNumerical I b fit c neg
 let norm:=normalise (globalWidth I b) neg raw.value
 let stored:=storeScalar raw.heap (global_large I b) norm.value
  (normalise_fits neg raw.value (raw_scalar_fits I b fit c neg)) (query_scalar_room I b fit c neg)
 ⟨stored.value,stored.heap,prep.bitOperations+raw.bitOperations+norm.bitOperations+stored.bitOperations+32*fee (globalWidth I b)⟩:=rfl

theorem full_query_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 ScalarRep (fullQuery I b fit c neg).heap (global_large I b) (fullQuery I b fit c neg).value (componentValue I c neg) := by
 let stored:=storeScalar (actualNumerical I b fit c neg).heap (global_large I b)
  (normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).value
  (normalise_fits neg _ (raw_scalar_fits I b fit c neg)) (query_scalar_room I b fit c neg)
 have rep : ScalarRep stored.heap (global_large I b) stored.value
   (normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).value :=
  store_scalar_rep (actualNumerical I b fit c neg).heap (global_large I b)
  (normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).value
  (normalise_fits neg _ (raw_scalar_fits I b fit c neg)) (query_scalar_room I b fit c neg)
 rw [signed_scalar_reference I b fit c neg] at rep
 rw [full_query_formula]
 exact rep

theorem full_query_fits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 Fits (globalWidth I b) (componentValue I c neg) := by
 have h:=normalise_fits neg _ (raw_scalar_fits I b fit c neg)
 rw [signed_scalar_reference I b fit c neg] at h
 exact h
end Ohlc.TenStore
