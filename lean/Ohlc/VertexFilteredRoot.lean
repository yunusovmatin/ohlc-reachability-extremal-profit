import Ohlc.VertexReverse

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

structure FilteredResult (q : Nat) where
  cache : Word q
  raw : Word q
  rawCount : Nat
  filtered : Word q
  filteredCount : Nat

structure FilteredRun (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) where
  result : Action (globalWidth I b) (FilteredResult (globalWidth I b))
  raw_rep : VerticesRep result.heap (global_large I b) result.value.raw (Weighted.vertexCandidates I)
  raw_count : result.value.rawCount=(Weighted.vertexCandidates I).length
  filtered_rep : VerticesRep result.heap (global_large I b) result.value.filtered
    ((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v)))
  filtered_count : result.value.filteredCount=((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).length
  cache_rep : CacheRep I result.heap (global_large I b) result.value.cache (buildCache I).value
  extended : Extension raw.result.heap result.heap
  next_le : result.heap.next≤200*(N I+1)^2
  words_le : result.heap.allocatedWords≤1200*(N I+1)^2
  charge : result.bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2

def assembleFiltered (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (empty : run.state.remaining=0)
    (stack : VerticesRep run.state.heap (global_large I b) run.state.output
      (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse))
    (count : run.state.accepted=((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).length)
    (rev : ReverseStage run.state.heap (global_large I b) run.state.output run.state.accepted (zeroWord _)) :
    FilteredRun I b fit raw := by
  have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
  have accepted : run.state.accepted≤(Weighted.vertexCandidates I).length := by
    rw [count]; exact List.length_filter_le _ _
  have nextState : run.state.heap.next=raw.result.heap.next+(Weighted.vertexCandidates I).length := by
    have eq:=run.state.next_eq; rw [empty] at eq; simpa using eq
  have wordsState : run.state.heap.allocatedWords=raw.result.heap.allocatedWords+7*(Weighted.vertexCandidates I).length := by
    have eq:=run.state.words_eq; rw [empty] at eq; simpa using eq
  refine ⟨⟨⟨raw.result.value.cache,raw.result.value.vertices,raw.result.value.count,rev.result.value,run.state.accepted⟩,
    rev.result.heap,raw.result.bitOperations+run.cost+rev.result.bitOperations+40*fee (globalWidth I b)⟩,
    ?_,raw.count_eq,?_,count,?_,?_,?_,?_,?_⟩
  · exact vertices_rep_extension (@extension_trans (globalWidth I b) raw.result.heap run.state.heap rev.result.heap
      run.state.extended rev.extended) (global_large I b) _ _ raw.represented
  · have len : (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse).length=run.state.accepted := by
      rw [List.length_reverse,count]
    have r:=rev.represented _ stack len [] .nil
    simpa only [List.reverse_reverse,List.append_nil] using r
  · exact cache_rep_extension I rev.extended (global_large I b) _ _ run.state.cache_rep
  · exact @extension_trans (globalWidth I b) raw.result.heap run.state.heap rev.result.heap run.state.extended rev.extended
  · rw [rev.next_eq,nextState]
    have base:=raw.next_le
    omega
  · rw [rev.words_eq,wordsState]
    have base:=raw.words_le
    omega
  · have r:=raw.charge; have c:=run.charge; have v:=rev.charge
    have rawC : raw.result.value.count≤32*(N I+1)^2 := Nat.le_trans (Nat.le_of_eq raw.count_eq) size
    have ac : run.state.accepted≤32*(N I+1)^2:=Nat.le_trans accepted size
    have cc:=Nat.mul_le_mul_right (1000*(N I+1)*fee (globalWidth I b)) rawC
    have norm : (32*(N I+1)^2)*(1000*(N I+1)*fee (globalWidth I b))=
      32000*(N I+1)^3*fee (globalWidth I b) := by
      have eq:=monomial_product 2 1 32 1000 (N I+1)
      simp only [Nat.pow_one] at eq
      calc
        _=((32*(N I+1)^2)*(1000*(N I+1)))*fee (globalWidth I b) := by ac_rfl
        _=_ := by rw [eq]
    rw [norm] at cc
    have vc:=Nat.mul_le_mul_right (fee (globalWidth I b)) (show 80*run.state.accepted+4≤2560*(N I+1)^2+4 by omega)
    have pow23 : (N I+1)^2≤(N I+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
    have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
    have widen:=Nat.mul_le_mul_right (fee (globalWidth I b)) pow23
    have unit:=Nat.mul_le_mul_right (fee (globalWidth I b)) one
    have tailBound : run.cost+rev.result.bitOperations+40*fee (globalWidth I b)≤34608*(N I+1)^3*fee (globalWidth I b) := by
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at c v cc vc widen unit ⊢
      omega
    have f:=Nat.mul_le_mul_left (34608*(N I+1)^3) (global_fee_linear I b)
    have fn : (34608*(N I+1)^3)*(16000000*(combinedWidth I b)^2)=553728000000*(N I+1)^3*(combinedWidth I b)^2 := by
      calc
        _=(34608*16000000)*(N I+1)^3*(combinedWidth I b)^2 := by ac_rfl
        _=_ := rfl
    rw [fn] at f
    have rawWide:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 120000000000 pow23)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tailBound r f rawWide ⊢
    omega

attribute [irreducible] assembleFiltered

def reverseCompleted (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (empty : run.state.remaining=0)
    (cursor : VertexCursor run.state.heap (global_large I b) run.state.output run.state.accepted) :
    ReverseStage run.state.heap (global_large I b) run.state.output run.state.accepted (zeroWord _) :=
  reverseStored run.state.heap (global_large I b) run.state.accepted run.state.output cursor (zeroWord _) (by
    have cap:=run.state.capacity
    rw [empty] at cap
    simpa only [Nat.mul_zero,Nat.add_zero] using cap)

attribute [irreducible] reverseCompleted

def finishFiltered (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) : FilteredRun I b fit raw :=
  let run:=fullFilter I b fit raw
  let reverse:=reverseCompleted I b fit raw run (full_filter_empty I b fit raw) (filtered_cursor I b fit raw)
  assembleFiltered I b fit raw run (full_filter_empty I b fit raw) (full_filter_stack I b fit raw).1
    (full_filter_stack I b fit raw).2 reverse

attribute [irreducible] finishFiltered

def filteredRun (I : Instance) (b : Nat) (fit : InputFits I b) : FilteredRun I b fit (generateRaw I b fit) :=
  finishFiltered I b fit (generateRaw I b fit)

attribute [irreducible] filteredRun

def executeVertices (I : Instance) (b : Nat) (fit : InputFits I b) :
    Action (globalWidth I b) (FilteredResult (globalWidth I b)) := (filteredRun I b fit).result

theorem filtered_values_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    (inspectVertices (executeVertices I b fit).heap (global_large I b) (executeVertices I b fit).value.filteredCount
      (executeVertices I b fit).value.filtered).value=
      (GraphBit.filterBits I b (buildCache I).value (PrepareBit.verticesBits I (buildCache I).value).value).value := by
  dsimp only [executeVertices]
  rw [(filteredRun I b fit).filtered_count,inspect_vertices_exact _ _ _ _ (filteredRun I b fit).filtered_rep,
    filter_bits_value,filtered_value,vertices_bits_value,vertex_work_value,vertex_candidates_agree]

theorem vertex_filter_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    VerticesRep (executeVertices I b fit).heap (global_large I b) (executeVertices I b fit).value.raw (Weighted.vertexCandidates I) ∧
    VerticesRep (executeVertices I b fit).heap (global_large I b) (executeVertices I b fit).value.filtered
      ((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))) ∧
    CacheRep I (executeVertices I b fit).heap (global_large I b) (executeVertices I b fit).value.cache (buildCache I).value ∧
    Extension (constructCache I b fit).heap (executeVertices I b fit).heap ∧
    (executeVertices I b fit).heap.next≤200*(N I+1)^2 ∧
    (executeVertices I b fit).heap.next<2^(globalWidth I b) ∧
    (executeVertices I b fit).heap.allocatedWords≤1200*(N I+1)^2 ∧
    (executeVertices I b fit).bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 := by
  dsimp only [executeVertices]
  let run:=filteredRun I b fit
  have cap:=vertex_total_capacity I b
  have next:=run.next_le
  exact ⟨run.raw_rep,run.filtered_rep,run.cache_rep,
    @extension_trans (globalWidth I b) (constructCache I b fit).heap (generateRaw I b fit).result.heap run.result.heap
      (generateRaw I b fit).extended run.extended,
    next,by change run.result.heap.next<2^(globalWidth I b); omega,run.words_le,run.charge⟩

theorem filter_prefix_values (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (n : Nat) (bound : n≤raw.result.value.count) :
    let run:=consumeFilter I b fit raw n (initialFilter I b fit raw) bound
    (inspectVertices run.state.heap (global_large I b) run.state.accepted run.state.output).value.reverse=
      ((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v)) := by
  let run:=consumeFilter I b fit raw n (initialFilter I b fit raw) bound
  have invariant:=filter_prefix_invariant I b fit raw n bound
  have len : run.state.accepted=((((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))).reverse).length := by
    rw [List.length_reverse]
    exact invariant.2.2.1
  change (inspectVertices run.state.heap (global_large I b) run.state.accepted run.state.output).value.reverse=_
  rw [len,inspect_vertices_exact _ _ _ _ invariant.2.1,List.reverse_reverse]

theorem stored_vertex_filter_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    (inspectVertices (executeVertices I b fit).heap (global_large I b) (executeVertices I b fit).value.filteredCount
      (executeVertices I b fit).value.filtered).value=
      (GraphBit.filterBits I b (buildCache I).value (PrepareBit.verticesBits I (buildCache I).value).value).value ∧
    (executeVertices I b fit).heap.next<2^(globalWidth I b) ∧
    (executeVertices I b fit).heap.allocatedWords≤1200*(N I+1)^2 ∧
    (executeVertices I b fit).bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 ∧
    (∀n,∀bound:n≤(generateRaw I b fit).result.value.count,
      let run:=consumeFilter I b fit (generateRaw I b fit) n (initialFilter I b fit (generateRaw I b fit)) bound
      (inspectVertices run.state.heap (global_large I b) run.state.accepted run.state.output).value.reverse=
        ((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))) := by
  have main:=vertex_filter_root I b fit
  exact ⟨filtered_values_exact I b fit,main.2.2.2.2.2.1,main.2.2.2.2.2.2.1,main.2.2.2.2.2.2.2,
    fun n bound=>filter_prefix_values I b fit (generateRaw I b fit) n bound⟩

end VertexArena
end Ohlc
