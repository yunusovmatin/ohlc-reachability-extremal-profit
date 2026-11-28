import RankedStore.PreparedClosure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

def actualClosure (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let prep:=StoredPreparation.prepare I b fit c true neg
  let ready : Prepared I b prep.heap prep.value c neg:=prepare_rep I b fit c true neg
  closurePrepared I b fit prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready]
    exact actual_closure_room I b fit c neg)

theorem actual_closure_basic (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep:=StoredPreparation.prepare I b fit c true neg
    let n:=(Bridge.vertices I).length
    let dim:=global_dimension I b n (canonical_size I)
    let out:=actualClosure I b fit c neg
    MatrixRep out.heap out.value dim
      (NumericalBit.closure (globalWidth I b) (preparedView I c neg).matrices.zero (preparedView I c neg).labels).value ∧
    Extension prep.heap out.heap ∧ out.heap.next≤prep.heap.next+closureNodes n ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤prep.heap.allocatedWords+closureFootprint n ∧
    MatrixValid out.heap out.value dim (n*(3*2^b)) ∧ out.bitOperations≤2048*(n+1)^3*fee (globalWidth I b) :=
  prepared_closure_root I b fit (StoredPreparation.prepare I b fit c true neg).heap
    (StoredPreparation.prepare I b fit c true neg).value c neg (prepare_rep I b fit c true neg) _

/-- Literally the unchanged reference closure at the original PreparedQuery,
    in its own dependent vertex dimension. This is a representation predicate,
    never a runtime decoder. -/
def QueryClosure (I : Instance) (b : Nat) (c : Component) (H : Heap (globalWidth I b))
    (ref : Word (globalWidth I b)) (p : PreparedQuery I c) : Prop:=
  MatrixRep H ref (queryDimension I b c p)
    (NumericalBit.closure (globalWidth I b) p.matrices.zero p.labels).value

theorem actual_closure_original_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    QueryClosure I b c (actualClosure I b fit c neg).heap (actualClosure I b fit c neg).value
      (queryPreparation I (buildCache I).value c true neg).value := by
  have sem : QueryClosure I b c (actualClosure I b fit c neg).heap (actualClosure I b fit c neg).value
      (preparedView I c neg):=(actual_closure_basic I b fit c neg).1
  rw [prepared_view_exact I c neg] at sem
  exact sem

theorem actual_closure_input_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (actualClosure I b fit c neg).bitOperations≤2000000000000000*(N I+1)^6*(combinedWidth I b)^2 := by
  have cost:=(actual_closure_basic I b fit c neg).2.2.2.2.2.2
  have size:=canonical_size I
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have plus : (Bridge.vertices I).length+1≤33*(N I+1)^2:=by omega
  have cubed:=Nat.pow_le_pow_left plus 3
  have eq : (33*(N I+1)^2)^3=35937*(N I+1)^6:=by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [eq] at cubed
  have scaled:=Nat.mul_le_mul (Nat.mul_le_mul_left 2048 cubed) (global_fee_linear I b)
  have normal : (2048*(35937*(N I+1)^6))*(16000000*(combinedWidth I b)^2)=
      1177583616000000*(N I+1)^6*(combinedWidth I b)^2:=by
    calc
      _=(2048*35937*16000000)*(N I+1)^6*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [normal] at scaled
  have loose:=Nat.mul_le_mul_right ((N I+1)^6*(combinedWidth I b)^2)
    (show 1177583616000000≤2000000000000000 by decide)
  simp only [Nat.mul_assoc] at cost scaled loose ⊢
  omega

theorem actual_closure_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (actualClosure I b fit c neg).heap.allocatedWords≤300000*(N I+1)^6 := by
  have bound:=(actual_closure_basic I b fit c neg).2.2.2.2.1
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
  have one : 1≤(N I+1)^6:=Nat.one_le_pow _ _ (by omega)
  rw [closure_footprint_polynomial] at bound
  omega

theorem actual_closure_next (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (actualClosure I b fit c neg).heap.next≤10000*(N I+1)^4 := by
  have bound:=(actual_closure_basic I b fit c neg).2.2.1
  have old:=prepare_next I b fit c true neg
  have size:=canonical_size I
  have sq:=Nat.pow_le_pow_left size 2
  have eq : (32*(N I+1)^2)^2=1024*(N I+1)^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [eq] at sq
  have rise:=raise_degree (show 0<N I+1 by omega) 6300 3 4 (by decide)
  have riseLinear:=raise_degree (show 0<N I+1 by omega) 160 2 4 (by decide)
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  rw [closure_nodes_polynomial] at bound
  omega

theorem actual_closure_bits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (actualClosure I b fit c neg).heap.allocatedWords*globalWidth I b≤24000000*(N I+1)^6*combinedWidth I b := by
  have h:=Nat.mul_le_mul (actual_closure_words I b fit c neg) (global_width_linear I b)
  have eq : (300000*(N I+1)^6)*(80*combinedWidth I b)=24000000*(N I+1)^6*combinedWidth I b:=by
    calc
      _=(300000*80)*(N I+1)^6*combinedWidth I b:=by ac_rfl
      _=_:=rfl
  rw [eq] at h
  exact h

/-- Closed original-input root for stored ranked zero-resource closure only.
    The bit counter starts at A1's completed stored result; it excludes graph
    preparation and does not assert binary powering or full A2 completion. -/
theorem actual_stored_closure_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let prep:=StoredPreparation.prepare I b fit c true neg
    let n:=(Bridge.vertices I).length
    let out:=actualClosure I b fit c neg
    QueryClosure I b c out.heap out.value (queryPreparation I (buildCache I).value c true neg).value ∧
    Extension prep.heap out.heap ∧ out.value.val<out.heap.next ∧
    out.heap.next≤10000*(N I+1)^4 ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤300000*(N I+1)^6 ∧
    out.heap.allocatedWords*globalWidth I b≤24000000*(N I+1)^6*combinedWidth I b ∧
    out.bitOperations≤2048*(n+1)^3*fee (globalWidth I b) ∧
    out.bitOperations≤2000000000000000*(N I+1)^6*(combinedWidth I b)^2 ∧
    (∀addr : Address (globalWidth I b),decodeAddress (globalWidth I b) (encodeAddress addr).1 (encodeAddress addr).2=some addr ∧
      natWidth (encodeAddress addr).1+natWidth (encodeAddress addr).2≤160*combinedWidth I b) := by
  have base:=actual_closure_basic I b fit c neg
  have sem:=actual_closure_original_exact I b fit c neg
  exact ⟨sem,base.2.1,sem.live,actual_closure_next I b fit c neg,base.2.2.2.1,
    actual_closure_words I b fit c neg,actual_closure_bits I b fit c neg,base.2.2.2.2.2.2,
    actual_closure_input_cost I b fit c neg,
    fun addr=>⟨decode_encode_address addr,Nat.le_trans (address_width (global_width_positive I b) addr)
      (by have h:=global_width_linear I b;omega)⟩⟩

end RankedStore
end Ohlc
