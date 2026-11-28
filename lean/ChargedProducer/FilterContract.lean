import ChargedProducer.Contracts
set_option autoImplicit false
namespace Ohlc.ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes ChargedGraph

/-- Exact work and history recorded by the inherited stored validity filter.
    The executable still recomputes instance widths around its store operations. -/
theorem filter_recorded_contract (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    let out := fullFilter I b fit raw
    raw.result.value.count≤32*(N I+1)^2 ∧ out.state.remaining=0 ∧
    out.state.heap.allocatedWords=raw.result.heap.allocatedWords+7*raw.result.value.count ∧
    Extension raw.result.heap out.state.heap ∧
    out.cost≤(32000*(N I+1)^3+4)*fee (globalWidth I b) ∧
    out.state.accepted=(filteredList I).length := by
  dsimp only
  let out := fullFilter I b fit raw
  have count : raw.result.value.count≤32*(N I+1)^2 := by
    rw [raw.count_eq]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
  have empty := full_filter_empty I b fit raw
  have words := out.state.words_eq
  change out.state.heap.allocatedWords=raw.result.heap.allocatedWords+
    7*((Weighted.vertexCandidates I).length-out.state.remaining) at words
  rw [empty,Nat.sub_zero,←raw.count_eq] at words
  have fuel := Nat.mul_le_mul_right (1000*(N I+1)*fee (globalWidth I b)) count
  have mixed : (32*(N I+1)^2)*(1000*(N I+1)*fee (globalWidth I b)) =
      32000*(N I+1)^3*fee (globalWidth I b) := by
    calc
      _ = (32*1000)*((N I+1)^2*(N I+1))*fee (globalWidth I b) := by ac_rfl
      _ = _ := by rw [←Nat.pow_succ]
  rw [mixed] at fuel
  have cost := Nat.le_trans out.charge (Nat.add_le_add_right fuel _)
  refine ⟨count,empty,words,out.state.extended,?_,(full_filter_stack I b fit raw).2⟩
  simpa only [Nat.add_mul] using cost

end Ohlc.ChargedProducer



