import PowerStore.Actual
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore

theorem closure_reserve_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (prepare I b fit c true neg).heap.allocatedWords+closureFootprint (Bridge.vertices I).length≤300000*(N I+1)^6 := by
 have old:=prepare_words I b fit c true neg
 have size:=canonical_size I
 have sq:=Nat.pow_le_pow_left size 2
 have cb:=Nat.pow_le_pow_left size 3
 have eq2 : (32*(N I+1)^2)^2=1024*(N I+1)^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
 have eq3 : (32*(N I+1)^2)^3=32768*(N I+1)^6:=by rw [Nat.mul_pow,←Nat.pow_mul]
 rw [eq2] at sq;rw [eq3] at cb
 have riseOld:=raise_degree (show 0<N I+1 by omega) 171000 5 6 (by decide)
 have riseSq:=raise_degree (show 0<N I+1 by omega) 15360 4 6 (by decide)
 have riseLinear:=raise_degree (show 0<N I+1 by omega) 480 2 6 (by decide)
 have one:=Nat.one_le_pow 6 (N I+1) (by omega)
 rw [closure_footprint_polynomial];omega

theorem footprint_bound (n : Nat) : footprint n≤9*(n+1)^2:=by dsimp only [footprint];grind

theorem resource_words_bound (n t A k : Nat) (positive : 1≤A) (kp : 1≤k) (size : n≤32*A^2) (depth : binaryDepth t≤k) :
 resourceWords n t≤49005*A^4*k := by
 have one:=Nat.one_le_pow 2 A (by omega)
 have plus : n+1≤33*A^2:=by omega
 have square:=Nat.pow_le_pow_left plus 2
 have eq : (33*A^2)^2=1089*A^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
 rw [eq] at square
 have foot:=footprint_bound n
 have scaled:=Nat.mul_le_mul_left 9 square
 have count : matrixCount t+2≤5*k:=by dsimp only [matrixCount];omega
 have fb : footprint n≤9801*A^4:=by omega
 have product:=Nat.mul_le_mul count fb
 dsimp only [resourceWords]
 calc
  _≤(5*k)*(9801*A^4):=product
  _=49005*A^4*k:=by calc
   _=(5*9801)*A^4*k:=by ac_rfl
   _=_:=rfl

theorem actual_numerical_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).heap.allocatedWords≤400000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
 have bound:=(actual_numerical_basic I b fit c neg).2.2.2.2.1
 have old:=closure_reserve_words I b fit c neg
 have res:=resource_words_bound (Bridge.vertices I).length (budget I.params c) (N I+1) (ceilLog2 (I.params.K+1))
  (by omega) (quota_depth_positive I) (canonical_size I) (depth_budget I _ (budget_le_quota I.params c))
 have rise:=raise_degree (show 0<N I+1 by omega) 49005 4 6 (by decide)
 have scaled:=Nat.mul_le_mul_right (ceilLog2 (I.params.K+1)) rise
 have loose:=Nat.mul_le_mul_right (ceilLog2 (I.params.K+1))
  (Nat.mul_le_mul_right ((N I+1)^6) (show 49005≤400000 by decide))
 dsimp only [numericalWords] at bound
 rw [Nat.mul_add,Nat.mul_one]
 omega

theorem numerical_word_capacity (I : Instance) (b : Nat) :
 400000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)<2^(globalWidth I b) := by
 let k:=ceilLog2 (I.params.K+1)
 have kp : k+1≤2^k:=Nat.succ_le_of_lt (show k<2^k from Nat.lt_two_pow_self)
 have a:=Nat.pow_le_pow_left (count_power_bound I) 6
 have eq : (2^(countLog I))^6=2^(6*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
 rw [eq] at a
 have mul:=Nat.mul_le_mul (Nat.mul_le_mul (show 400000≤524288 by decide) a) kp
 have norm : (524288*2^(6*countLog I))*2^k=2^(6*countLog I+k+19):=by
  rw [Nat.pow_add,Nat.pow_add];change (524288*2^(6*countLog I))*2^k=(2^(6*countLog I)*2^k)*524288;ac_rfl
 rw [norm] at mul
 have step:=Nat.pow_lt_pow_right (by decide : 1<2) (show 6*countLog I+k+19<6*countLog I+k+20 by omega)
 have exp : 6*countLog I+k+20≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth,k];omega
 exact Nat.lt_of_le_of_lt mul (Nat.lt_of_lt_of_le step (Nat.pow_le_pow_right (by decide : 0<2) exp))

theorem actual_numerical_next (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).heap.next≤11000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1) :=
 Nat.le_trans (actual_numerical_basic I b fit c neg).2.2.1 (total_nodes_bound I b fit c neg _ (budget_le_quota I.params c))

theorem actual_numerical_storage_bits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).heap.allocatedWords*globalWidth I b≤
 32000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b := by
 have h:=Nat.mul_le_mul (actual_numerical_words I b fit c neg) (global_width_linear I b)
 have norm : (400000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1))*(80*combinedWidth I b)=
  32000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b:=by
   calc
    _=(400000*80)*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b:=by ac_rfl
    _=_:=rfl
 rw [norm] at h;exact h
end Ohlc.PowerStore
