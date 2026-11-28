import RawFilter.Filter
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.RawFilter
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def assembleFilteredAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (empty : run.state.remaining=0)
    (stack : VerticesRep run.state.heap (global_large I b) run.state.output
      (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse))
    (count : run.state.accepted=((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).length)
    (zero : Word (globalWidth I b)) (zero_eq : zero=zeroWord (globalWidth I b))
    (rev : ReverseStage run.state.heap (global_large I b) run.state.output run.state.accepted zero) :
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
    rev.result.heap,raw.result.bitOperations+run.cost+rev.result.bitOperations+40*fee w⟩,
    ?_,raw.count_eq,?_,count,?_,?_,?_,?_,?_⟩
  · exact vertices_rep_extension (@extension_trans (globalWidth I b) raw.result.heap run.state.heap rev.result.heap
      run.state.extended rev.extended) (global_large I b) _ _ raw.represented
  · have len : (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse).length=run.state.accepted := by
      rw [List.length_reverse,count]
    have emptyZero : VerticesRep run.state.heap (global_large I b) zero [] := by rw [zero_eq]; exact .nil
    have r:=rev.represented _ stack len [] emptyZero
    simpa only [List.reverse_reverse,List.append_nil] using r
  · exact cache_rep_extension I rev.extended (global_large I b) _ _ run.state.cache_rep
  · exact @extension_trans (globalWidth I b) raw.result.heap run.state.heap rev.result.heap run.state.extended rev.extended
  · rw [rev.next_eq,nextState]
    have base:=raw.next_le
    omega
  · rw [rev.words_eq,wordsState]
    have base:=raw.words_le
    omega
  · simp only [width]
    have r:=raw.charge; have c:=run.charge; have v:=rev.charge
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
    simp only [Nat.mul_assoc] at tailBound r f rawWide ⊢
    omega

def reverseAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (n : Nat) → (source : Word q) →
    VertexCursor H large source n → (tail : Word q) → H.next+n<2^q → ReverseStage H large source n tail :=
  atWidth w width (fun k => @reverseStored k)

def reverseCompletedAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (empty : run.state.remaining=0)
    (cursor : VertexCursor run.state.heap (global_large I b) run.state.output run.state.accepted)
    (zero : Word (globalWidth I b)) :
    ReverseStage run.state.heap (global_large I b) run.state.output run.state.accepted zero :=
  reverseAt w width run.state.heap (global_large I b) run.state.accepted run.state.output cursor zero (by
    have cap:=run.state.capacity
    rw [empty] at cap
    simpa only [Nat.mul_zero,Nat.add_zero] using cap)

private theorem filter_finished_props (I : Instance) (b : Nat) (fit : InputFits I b)
    (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (eq : run=fullFilter I b fit raw) :
    run.state.remaining=0 ∧
    VertexCursor run.state.heap (global_large I b) run.state.output run.state.accepted ∧
    VerticesRep run.state.heap (global_large I b) run.state.output
      (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse) ∧
    run.state.accepted=((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).length := by
  subst run
  have h := full_filter_stack I b fit raw
  exact ⟨full_filter_empty I b fit raw,filtered_cursor I b fit raw,h.1,h.2⟩

attribute [local irreducible] fullFilterAt

def finishOn (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (eq : run=fullFilter I b fit raw) : FilteredRun I b fit raw :=
  have h := filter_finished_props I b fit raw run eq
  let zero := zeroAt w width
  let finish := reverseCompletedAt I b w width fit raw run h.1 h.2.1 zero
  assembleFilteredAt I b w width fit raw run h.1 h.2.2.1 h.2.2.2 zero (zero_at_exact w width) finish

def finishFilteredAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) : FilteredRun I b fit raw :=
  finishOn I b w width fit raw (fullFilterAt I b w width fit raw) (full_filter_at_exact I b w width fit raw)

private theorem finish_on_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit)
    (run : FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count)
    (eq : run=fullFilter I b fit raw) :
    finishOn I b w width fit raw run eq=finishFiltered I b fit raw := by
  subst run
  subst w
  unfold finishOn finishFiltered
  unfold reverseCompletedAt reverseCompleted assembleFilteredAt assembleFiltered reverseAt zeroAt atWidth
  rfl

theorem finish_filtered_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) :
    finishFilteredAt I b w width fit raw=finishFiltered I b fit raw :=
  finish_on_exact I b w width fit raw _ (full_filter_at_exact I b w width fit raw)

end Ohlc.RawFilter
