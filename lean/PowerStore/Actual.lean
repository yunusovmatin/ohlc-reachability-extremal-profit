import PowerStore.PreparedRoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore

def actualNumerical (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) : Action (globalWidth I b) Weight :=
 let prep:=StoredPreparation.prepare I b fit c true neg
 let ready : Prepared I b prep.heap prep.value c neg:=prepare_rep I b fit c true neg
 numericalPrepared I b fit prep.heap prep.value c neg ready (by
  rw [loaded_count I b prep.heap prep.value c neg ready,loaded_budget_value I b prep.heap prep.value c neg ready]
  exact Nat.lt_of_le_of_lt (total_nodes_bound I b fit c neg (budget I.params c) (budget_le_quota I.params c)) (total_address_capacity I b))

theorem actual_numerical_basic (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 let n:=(Bridge.vertices I).length
 let t:=budget I.params c
 let prep:=StoredPreparation.prepare I b fit c true neg
 let out:=actualNumerical I b fit c neg
 out.value=preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value t ∧
 Extension prep.heap out.heap ∧ out.heap.next≤prep.heap.next+numericalNodes n t ∧
 out.heap.next<2^(globalWidth I b) ∧ out.heap.allocatedWords≤prep.heap.allocatedWords+numericalWords n t ∧
 out.bitOperations≤16384*(n+1)^3*(binaryDepth t+1)*fee (globalWidth I b) :=
 prepared_numerical_root I b fit (StoredPreparation.prepare I b fit c true neg).heap
  (StoredPreparation.prepare I b fit c true neg).value c neg (prepare_rep I b fit c true neg) _

theorem actual_numerical_input_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 (actualNumerical I b fit c neg).bitOperations≤20000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
 have cost:=(actual_numerical_basic I b fit c neg).2.2.2.2.2
 have size:=canonical_size I
 have one:=Nat.one_le_pow 2 (N I+1) (by omega)
 have plus : (Bridge.vertices I).length+1≤33*(N I+1)^2:=by omega
 have cube:=Nat.pow_le_pow_left plus 3
 have eq : (33*(N I+1)^2)^3=35937*(N I+1)^6:=by rw [Nat.mul_pow,←Nat.pow_mul]
 rw [eq] at cube
 have kd:=depth_budget I (budget I.params c) (budget_le_quota I.params c)
 have kp:=quota_depth_positive I
 have depth : binaryDepth (budget I.params c)+1≤2*ceilLog2 (I.params.K+1):=by omega
 have scaled:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 16384 cube) depth) (global_fee_linear I b)
 have norm : (16384*(35937*(N I+1)^6)*(2*ceilLog2 (I.params.K+1)))*(16000000*(combinedWidth I b)^2)=
  18841337856000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
  calc
   _=(16384*35937*2*16000000)*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2:=by ac_rfl
   _=_:=rfl
 rw [norm] at scaled
 have loose:=Nat.mul_le_mul_right ((N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2)
  (show 18841337856000000≤20000000000000000 by decide)
 simp only [Nat.mul_assoc] at cost scaled loose ⊢;omega
end Ohlc.PowerStore
