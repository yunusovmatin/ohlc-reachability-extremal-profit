import TenStore.Query
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

theorem query_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (fullQuery I b fit c neg).bitOperations≤100000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
 have prep:=prepare_cost I b fit c true neg
 have signed:=signed_numerical_cost I b fit c neg
 have rise:=raise_degree (show 0<N I+1 by omega) 60000000000000000 5 6 (by decide)
 have kp:=quota_depth_positive I
 have scaled:=Nat.mul_le_mul_left (60000000000000000*(N I+1)^6) kp
 simp only [Nat.mul_one] at scaled
 have bigprep:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.le_trans rise scaled)
 have oneA:=Nat.one_le_pow 6 (N I+1) (by omega)
 have one:=Nat.mul_le_mul oneA kp
 have slack:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
  (Nat.mul_le_mul_left 10000000000000000 one)
 have store:=store_scalar_cost (actualNumerical I b fit c neg).heap (global_large I b)
  (normalise (globalWidth I b) neg (actualNumerical I b fit c neg).value).value
  (normalise_fits neg _ (raw_scalar_fits I b fit c neg)) (query_scalar_room I b fit c neg)
 have f:=global_fee_linear I b
 rw [signedNumerical.eq_def] at signed
 dsimp only at signed
 rw [full_query_formula]
 dsimp only
 simp only [Nat.mul_assoc,Nat.one_mul] at prep signed rise scaled bigprep slack store f ⊢
 omega

theorem query_next (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (fullQuery I b fit c neg).heap.next≤12000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1) := by
 have h:=actual_numerical_next I b fit c neg
 have oneA:=Nat.one_le_pow 4 (N I+1) (by omega)
 have kp : 1≤ceilLog2 (I.params.K+1)+1:=by omega
 have one:=Nat.mul_le_mul oneA kp
 rw [full_query_formula]
 dsimp only
 rw [store_scalar_next]
 simp only [Nat.mul_assoc,Nat.one_mul] at h one ⊢;omega

theorem query_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (fullQuery I b fit c neg).heap.allocatedWords≤500000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
 have h:=actual_numerical_words I b fit c neg
 have oneA:=Nat.one_le_pow 6 (N I+1) (by omega)
 have kp : 1≤ceilLog2 (I.params.K+1)+1:=by omega
 have one:=Nat.mul_le_mul oneA kp
 rw [full_query_formula]
 dsimp only
 rw [store_scalar_words]
 simp only [Nat.mul_assoc,Nat.one_mul] at h one ⊢;omega

theorem arena_capacity (I : Instance) (b : Nat) :
 500000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)<2^(globalWidth I b) := by
 let k:=ceilLog2 (I.params.K+1)
 have kp : k+1≤2^k:=Nat.succ_le_of_lt (show k<2^k from Nat.lt_two_pow_self)
 have a:=Nat.pow_le_pow_left (count_power_bound I) 6
 have eq : (2^(countLog I))^6=2^(6*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
 rw [eq] at a
 have mul:=Nat.mul_le_mul (Nat.mul_le_mul (show 500000≤524288 by decide) a) kp
 have norm : (524288*2^(6*countLog I))*2^k=2^(6*countLog I+k+19):=by
  rw [Nat.pow_add,Nat.pow_add];change (524288*2^(6*countLog I))*2^k=(2^(6*countLog I)*2^k)*524288;ac_rfl
 rw [norm] at mul
 have step:=Nat.pow_lt_pow_right (by decide : 1<2) (show 6*countLog I+k+19<6*countLog I+k+20 by omega)
 have exp : 6*countLog I+k+20≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth,k];omega
 exact Nat.lt_of_le_of_lt mul (Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide : 0<2) exp))

theorem query_next_finite (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (fullQuery I b fit c neg).heap.next<2^(globalWidth I b) := by
 rw [full_query_formula]
 dsimp only
 rw [store_scalar_next]
 exact query_scalar_room I b fit c neg

theorem query_words_finite (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (fullQuery I b fit c neg).heap.allocatedWords<2^(globalWidth I b) :=
 Nat.lt_of_le_of_lt (query_words I b fit c neg) (arena_capacity I b)
end Ohlc.TenStore
