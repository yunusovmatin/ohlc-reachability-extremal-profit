import PowerStore.Numerical
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore

theorem quota_depth_positive (I : Instance) : 1≤ceilLog2 (I.params.K+1) := by
 rw [ceil_log2_quota];exact Total.quota_depth_positive I.params

theorem depth_budget (I : Instance) (t : Nat) (small : t≤I.params.K) : binaryDepth t≤ceilLog2 (I.params.K+1) := by
 rw [ceil_log2_quota];exact binary_depth_mono small

theorem query_numerical_margin (I : Instance) (b : Nat) (c : Component) (neg : Bool) (t : Nat) (small : t≤I.params.K) :
 (t+1)*((Bridge.vertices I).length*(3*2^b)+3*2^b+(Bridge.vertices I).length*(3*2^b))<2^(globalWidth I b) := by
 let n:=(Bridge.vertices I).length
 let M:=3*2^b
 let D:=n*M+M+n*M
 have data:=NumericalBit.query_data I b c (preparedView I c neg)
 change natWidth (2*((I.params.K+1)*D))+2≤globalWidth I b at data
 have mag:=nat_magnitude (2*((I.params.K+1)*D))
 have grow:=Nat.pow_le_pow_right (by decide : 0<2) (show natWidth (2*((I.params.K+1)*D))≤globalWidth I b by omega)
 have le:=Nat.mul_le_mul_right D (show t+1≤I.params.K+1 by omega)
 change (t+1)*D<2^(globalWidth I b)
 omega

theorem loaded_numerical_safe_canonical (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg) (t : Nat) (small : t≤I.params.K) :
 NumericalSafe H (loadPrepared H ref (record_space I b)).value.zero (loadPrepared H ref (record_space I b)).value.one
  (global_dimension I b (Bridge.vertices I).length (canonical_size I)) t := by
 have mats:=loaded_matrices I b H ref c neg ready
 have u:=(actual_query_adjacencies I b fit (buildCache I).value c neg).2
 rw [←prepared_view_exact I c neg] at u
 exact ⟨3*2^b,loaded_zero_canonical I b fit H ref c neg ready,
  ⟨(preparedView I c neg).matrices.one,mats.one,u⟩,query_numerical_margin I b c neg t small⟩

theorem numerical_safe_dimension_congr {q : Nat} (H : Heap q) (a u : Word q) (t n m : Nat) (eq : n=m)
 (dn : Dimension q n) (dm : Dimension q m) (safe : NumericalSafe H a u dn t) : NumericalSafe H a u dm t := by
 subst m;exact safe

def loadedNumericalSafe (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg) :
 NumericalSafe H (loadPrepared H ref (record_space I b)).value.zero (loadPrepared H ref (record_space I b)).value.one
 (loadedDimension I b H ref c neg ready) (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val := by
 apply numerical_safe_dimension_congr H _ _ _ _ _ (loaded_count I b H ref c neg ready).symm
  (global_dimension I b (Bridge.vertices I).length (canonical_size I)) _
 apply loaded_numerical_safe_canonical I b fit H ref c neg ready
 rw [loaded_budget_value I b H ref c neg ready]
 exact budget_le_quota I.params c

theorem dimension_stride_bound (n A : Nat) (positive : 1≤A) (size : n≤32*A^2) : stride n≤65*A^2 := by
 have one:=Nat.one_le_pow 2 A (by omega)
 dsimp only [stride];omega

theorem resource_nodes_bound (n t A k : Nat) (positive : 1≤A) (kp : 1≤k) (size : n≤32*A^2) (depth : binaryDepth t≤k) :
 resourceNodes n t≤325*A^2*k := by
 have stride:=dimension_stride_bound n A positive size
 have count : matrixCount t+2≤5*k:=by dsimp only [matrixCount];omega
 have bound:=Nat.mul_le_mul count stride
 dsimp only [resourceNodes]
 calc
  _≤(5*k)*(65*A^2):=bound
  _=325*A^2*k:=by calc
   _=(5*65)*A^2*k:=by ac_rfl
   _=_:=rfl

theorem total_nodes_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) (t : Nat) (small : t≤I.params.K) :
 (prepare I b fit c true neg).heap.next+numericalNodes (Bridge.vertices I).length t≤
 11000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1) := by
 have old:=prepare_next I b fit c true neg
 have size:=canonical_size I
 have sq:=Nat.pow_le_pow_left size 2
 have sqeq : (32*(N I+1)^2)^2=1024*(N I+1)^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
 rw [sqeq] at sq
 have first:=raise_degree (show 0<N I+1 by omega) 6300 3 4 (by decide)
 have lin:=raise_degree (show 0<N I+1 by omega) 160 2 4 (by decide)
 have r:=resource_nodes_bound (Bridge.vertices I).length t (N I+1) (ceilLog2 (I.params.K+1))
  (by omega) (quota_depth_positive I) size (depth_budget I t small)
 have rise:=raise_degree (show 0<N I+1 by omega) 325 2 4 (by decide)
 have scale:=Nat.mul_le_mul_right (ceilLog2 (I.params.K+1)) rise
 have products:=Nat.mul_le_mul_right (ceilLog2 (I.params.K+1))
  (Nat.mul_le_mul_right ((N I+1)^4) (show 325≤11000 by decide))
 have one:=Nat.one_le_pow 4 (N I+1) (by omega)
 dsimp only [numericalNodes]
 rw [closure_nodes_polynomial]
 rw [Nat.mul_add,Nat.mul_one]
 omega

theorem total_address_capacity (I : Instance) (b : Nat) :
 11000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1)<2^(globalWidth I b) := by
 let k:=ceilLog2 (I.params.K+1)
 have kp : k+1≤2^k:=Nat.succ_le_of_lt (show k<2^k from Nat.lt_two_pow_self)
 have a:=Nat.pow_le_pow_left (count_power_bound I) 4
 have eq : (2^(countLog I))^4=2^(4*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
 rw [eq] at a
 have mul:=Nat.mul_le_mul (Nat.mul_le_mul (show 11000≤16384 by decide) a) kp
 have norm : (16384*2^(4*countLog I))*2^k=2^(4*countLog I+k+14):=by
  rw [Nat.pow_add,Nat.pow_add];change (16384*2^(4*countLog I))*2^k=(2^(4*countLog I)*2^k)*16384;ac_rfl
 rw [norm] at mul
 have step:=Nat.pow_lt_pow_right (by decide : 1<2) (show 4*countLog I+k+14<4*countLog I+k+15 by omega)
 have exp : 4*countLog I+k+15≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth,k];omega
 have grow:=Nat.pow_le_pow_right (by decide : 0<2) exp
 exact Nat.lt_of_le_of_lt mul (Nat.lt_of_lt_of_le step grow)
end Ohlc.PowerStore
