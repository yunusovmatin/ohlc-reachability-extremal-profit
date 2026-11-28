import RankedStore.Prepared

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

theorem order_prepared_charge (n F S : Nat) (h : S≤320*(n+1)^2*F) :
    44*F+S+32*F≤400*(n+1)^2*F := by grind

theorem prepared_order_root (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg)
    (room : H.next+(loadPrepared H ref (record_space I b)).value.count.val+
      (loadPrepared H ref (record_space I b)).value.count.val^2<2^(globalWidth I b)) :
    let n:=(Bridge.vertices I).length
    let dim:=global_dimension I b n (canonical_size I)
    let out:=orderPrepared I b H ref c neg ready room
    IndexRep out.heap (global_large I b) dim out.value
      (NumericalBit.sort (globalWidth I b) (preparedView I c neg).labels (NumericalBit.indices (globalWidth I b) n).value).value ∧
    Extension H out.heap ∧ out.heap.next≤H.next+n+n^2 ∧
    out.heap.allocatedWords≤H.allocatedWords+4*(n+n^2) ∧
    out.bitOperations≤400*(n+1)^2*fee (globalWidth I b) := by
  let n:=(Bridge.vertices I).length
  let dim:=global_dimension I b n (canonical_size I)
  let f:=loadPrepared H ref (record_space I b)
  have count:=loaded_count I b H ref c neg ready
  let canonicalRoom : H.next+n+n^2<2^(globalWidth I b):=by rw [count] at room;exact room
  let sorted:=order H (global_large I b) dim f.value.labels canonicalRoom
  have ranks:=loaded_ranks I b H ref c neg ready
  have sem:=order_exact H (global_large I b) dim f.value.labels canonicalRoom ranks.live
  have labels:=label_view_rank_rep H f.value.labels dim (preparedView I c neg).labels
    (queryRankSpace I b c (preparedView I c neg)) ranks
  rw [labels] at sem
  have cost:=order_prepared_charge n (fee (globalWidth I b)) sorted.result.bitOperations sorted.charged
  rw [order_prepared_formula I b H ref c neg ready room dim canonicalRoom]
  dsimp only
  refine ⟨sem,sorted.extended,?_,sorted.words_le,?_⟩
  · change sorted.result.heap.next≤H.next+n+n^2
    have h:=sorted.next_le;omega
  · rw [load_prepared_cost]
    exact cost

theorem quartic_capacity (I : Instance) (b : Nat) : 100000*(N I+1)^4<2^(globalWidth I b) := by
  have power:=Nat.pow_le_pow_left (count_power_bound I) 4
  have eq : (2^(countLog I))^4=2^(4*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
  rw [eq] at power
  have scaled:=Nat.mul_le_mul (show 100000≤131072 by decide) power
  have same : 131072*2^(4*countLog I)=2^(4*countLog I+17):=by
    rw [Nat.pow_add];change 131072*2^(4*countLog I)=2^(4*countLog I)*131072;ac_rfl
  rw [same] at scaled
  have step : 2^(4*countLog I+17)<2^(4*countLog I+18):=
    Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have exponent : 4*countLog I+18≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth];omega
  have mono:=Nat.pow_le_pow_right (by decide : 0<2) exponent
  omega

theorem actual_order_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (StoredPreparation.prepare I b fit c true neg).heap.next+(Bridge.vertices I).length+
      (Bridge.vertices I).length^2<2^(globalWidth I b) := by
  have old:=prepare_next I b fit c true neg
  have size:=canonical_size I
  have squared:=Nat.pow_le_pow_left size 2
  have eq : (32*(N I+1)^2)^2=1024*(N I+1)^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [eq] at squared
  have rise:=raise_degree (show 0<N I+1 by omega) 6300 3 4 (by decide)
  have rise2:=raise_degree (show 0<N I+1 by omega) 32 2 4 (by decide)
  have cap:=quartic_capacity I b
  omega

def actualOrder (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let prep:=StoredPreparation.prepare I b fit c true neg
  let ready : Prepared I b prep.heap prep.value c neg:=prepare_rep I b fit c true neg
  orderPrepared I b prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready]
    exact actual_order_room I b fit c neg)

theorem actual_order_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep:=StoredPreparation.prepare I b fit c true neg
    let n:=(Bridge.vertices I).length
    let dim:=global_dimension I b n (canonical_size I)
    let out:=actualOrder I b fit c neg
    IndexRep out.heap (global_large I b) dim out.value
      (NumericalBit.sort (globalWidth I b) (preparedView I c neg).labels
        (NumericalBit.indices (globalWidth I b) n).value).value ∧
    Extension prep.heap out.heap ∧ out.heap.next≤prep.heap.next+n+n^2 ∧
    out.heap.allocatedWords≤prep.heap.allocatedWords+4*(n+n^2) ∧
    out.bitOperations≤400*(n+1)^2*fee (globalWidth I b) :=
  prepared_order_root I b (StoredPreparation.prepare I b fit c true neg).heap
    (StoredPreparation.prepare I b fit c true neg).value c neg (prepare_rep I b fit c true neg) _

end RankedStore
end Ohlc
