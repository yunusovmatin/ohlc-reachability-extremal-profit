import ChargedGraph.Bounds
set_option autoImplicit false
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes

/-- The first frontend operation can be replaced without weakening its binary
    representation. Its source count is still a measured input traversal. -/
theorem source_configuration_contract (I : Instance) (b : Nat) (fit : InputFits I b) :
    let q := configuration I b
    let r := observeCached I b fit q.value (configuration_value I b)
    r.value.2=I.globalHigh ∧ r.heap.allocatedWords=20*N I ∧
      r.bitOperations≤(223*N I+22)*fee q.value ∧
      PricesRep r.heap (global_large I b) r.value.1 (observedPrices I.bars) := by
  dsimp only
  obtain ⟨cost,words⟩ := observe_cached_bound I b fit _ (configuration_value I b)
  refine ⟨?_,words,cost,?_⟩ <;> rw [observe_cached_exact]
  · exact observed_input_high I b fit
  · exact observed_input_rep I b fit

/-- One evaluation of the filter's inherited fuel uses the raw count already
    represented by the store. This bounds the multiplicity of its recursion,
    independently of the number of surviving vertices. -/
theorem raw_filter_fuel_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    (generateRaw I b fit).result.value.count≤32*(N I+1)^2 := by
  rw [(generateRaw I b fit).count_eq]
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I

end Ohlc.ChargedGraph

