import RawFilter.Finish
import ChargedProducer.FilterContract
set_option autoImplicit false
set_option maxRecDepth 8192

namespace Ohlc.RawFilter
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena ChargedProducer CanonicalArena

def rawCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : RawRun I b fit :=
  rawFromCacheAt I b fit w same (cacheCached I b fit w same) (cache_cached_exact I b fit w same)

def filteredCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) :=
  finishFilteredAt I b w same fit (rawCached I b fit w same)

def verticesAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : Action (globalWidth I b) (FilteredResult (globalWidth I b)) :=
  (filteredCached I b fit w same).result

theorem raw_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : rawCached I b fit w same=generateRaw I b fit :=
  raw_from_cache_at_exact I b fit w same _ _

theorem vertices_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b) : verticesAt I b fit w same=executeVertices I b fit := by
  unfold verticesAt filteredCached executeVertices filteredRun
  rw [finish_filtered_at_exact,raw_cached_exact]

/-- At each completed prefix, the store owns exactly the written vertex
    nodes, including the scratch vertex allocated on each rejecting step. -/
theorem stored_filter_prefix (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (raw : RawRun I b fit) (n : Nat)
    (fuel : n≤raw.result.value.count) :
    let run := consumeFilterAt I b w width fit raw n (initialFilterAt I b w width fit raw) fuel
    run.state.remaining=raw.result.value.count-n ∧
    VerticesRep run.state.heap (global_large I b) run.state.source ((Weighted.vertexCandidates I).drop n) ∧
    VerticesRep run.state.heap (global_large I b) run.state.output
      ((((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))).reverse) ∧
    run.state.accepted=(((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))).length ∧
    CacheRep I run.state.heap (global_large I b) raw.result.value.cache (buildCache I).value ∧
    Extension raw.result.heap run.state.heap ∧
    run.state.heap.next=raw.result.heap.next+n ∧
    run.state.heap.allocatedWords=raw.result.heap.allocatedWords+7*n ∧
    run.state.heap.next+2*run.state.remaining+run.state.accepted<2^w ∧
    run.cost≤(1000*n*(N I+1)+4)*fee w := by
  dsimp only
  let run := consumeFilterAt I b w width fit raw n (initialFilterAt I b w width fit raw) fuel
  have remaining : run.state.remaining=raw.result.value.count-n := run.remaining_eq
  have allocated := run.state.words_eq
  have next := run.state.next_eq
  rw [←raw.count_eq,remaining,Nat.sub_sub_self fuel] at allocated next
  have prior :=  filter_prefix_invariant I b fit raw n fuel
  dsimp only at prior
  have sameState (x y : FilterState I b fit raw) (eq : x=y)
      (xf : n≤x.remaining) (yf : n≤y.remaining) :
      (consumeFilter I b fit raw n x xf).state=(consumeFilter I b fit raw n y yf).state := by
    cases eq
    rfl
  have agreed : run.state= (consumeFilter I b fit raw n (initialFilter I b fit raw) fuel).state := by
    unfold run
    rw [consume_filter_at_exact]
    exact sameState _ _ (initial_filter_at_exact I b w width fit raw) _ _
  refine ⟨remaining,?_,?_,?_,run.state.cache_rep,run.state.extended,next,allocated,?_,?_⟩
  · rw [agreed]; exact prior.1
  · rw [agreed]; exact prior.2.1
  · rw [agreed]; exact prior.2.2.1
  · change run.state.heap.next+2*run.state.remaining+run.state.accepted<2^w
    rw [congrArg (fun u : Nat => 2^u) width]
    exact run.state.capacity
  · change run.cost≤(1000*n*(N I+1)+4)*fee w
    rw [congrArg fee width]
    simpa only [Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 1000] using run.charge

theorem stored_full_filter (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (raw : RawRun I b fit) :
    let run := fullFilterAt I b w width fit raw
    raw.result.value.count≤32*(N I+1)^2 ∧ run.state.remaining=0 ∧
    run.state.heap.allocatedWords=raw.result.heap.allocatedWords+7*raw.result.value.count ∧
    Extension raw.result.heap run.state.heap ∧
    run.cost≤(32000*(N I+1)^3+4)*fee w ∧
    run.state.accepted=(filteredList I).length := by
  dsimp only
  rw [full_filter_at_exact]
  simpa only [width] using filter_recorded_contract I b fit raw

/-- Cost and representation for the actual local path; the already cached
    prefix's charge remains in the returned counter. -/
theorem raw_filter_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) :
    let raw := rawCached I b fit w width
    let run := filteredCached I b fit w width
    let cache := cacheCached I b fit w width
    run.result=ChargedProducer.verticesCached I b fit w width ∧
    ContextRep I raw.result.heap (global_large I b) raw.result.value.context ∧
    VerticesRep run.result.heap (global_large I b) run.result.value.raw (Weighted.vertexCandidates I) ∧
    VerticesRep run.result.heap (global_large I b) run.result.value.filtered (filteredList I) ∧
    run.result.value.rawCount=(Weighted.vertexCandidates I).length ∧
    run.result.value.filteredCount=(filteredList I).length ∧
    CacheRep I run.result.heap (global_large I b) run.result.value.cache (buildCache I).value ∧
    Extension cache.heap run.result.heap ∧
    run.result.heap.next<2^w ∧
    run.result.heap.allocatedWords≤1200*(N I+1)^2 ∧
    run.result.bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 := by
  dsimp only
  let raw := rawCached I b fit w width
  let run := filteredCached I b fit w width
  have ext : Extension (cacheCached I b fit w width).heap raw.result.heap :=
    (raw_from_cache_contract I b fit w width _ _).2.2.2.2.2.2.1
  have addr : run.result.heap.next<2^w := by
    have c : 300*(N I+1)^2<2^w := by simpa only [width] using vertex_total_capacity I b
    have n := run.next_le
    omega
  exact ⟨(vertices_at_exact I b fit w width).trans (vertices_cached_exact I b fit w width).symm,
    raw.context_rep,run.raw_rep,run.filtered_rep,run.raw_count,run.filtered_count,run.cache_rep,
    @extension_trans (globalWidth I b) _ _ _ ext run.extended,addr,run.words_le,run.charge⟩

end Ohlc.RawFilter

