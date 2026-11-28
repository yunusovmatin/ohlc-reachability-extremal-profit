import RawFilter
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CanonicalProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def dedupKernelAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (n : Nat) → (source : Word q) →
    VertexCursor H large source n → H.next+n<2^q → DedupStage H large source n :=
  RawFilter.atWidth w width (fun k => @dedupStored k)

def deduplicateAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit) :
    DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount :=
  let pn : prior.value.filteredCount=(filteredList I).length := by rw [prior_eq]; exact (filteredRun I b fit).filtered_count
  let rep : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [prior_eq]; exact (filteredRun I b fit).filtered_rep
  let cursor : VertexCursor prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount :=
    ⟨filteredList I,pn.symm,rep,filtered_fits I b fit⟩
  dedupKernelAt w width prior.heap (global_large I b) prior.value.filteredCount prior.value.filtered cursor (by
    have a : prior.heap.next≤200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).next_le
    have r:=filtered_size I
    have cap:=vertex_total_capacity I b
    rw [pn]; omega)


theorem deduplicate_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (eq : prior=executeVertices I b fit) :
    deduplicateAt I b w width fit prior eq=deduplicateInput I b fit prior eq := by
  subst w
  unfold deduplicateAt deduplicateInput dedupKernelAt RawFilter.atWidth
  rfl

theorem deduplicate_at_contract (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (eq : prior=executeVertices I b fit) :
    let out := deduplicateAt I b w width fit prior eq
    VerticesRep out.result.heap (global_large I b) out.result.value.1 (Bridge.vertices I) ∧
    VerticesRep out.result.heap (global_large I b) prior.value.filtered (filteredList I) ∧
    out.result.value.2=(Bridge.vertices I).length ∧ Extension prior.heap out.result.heap ∧
    out.result.heap.next=prior.heap.next+out.result.value.2 ∧
    out.result.heap.allocatedWords=prior.heap.allocatedWords+7*out.result.value.2 ∧
    out.result.bitOperations≤(50*prior.value.filteredCount^2+150*prior.value.filteredCount+4)*fee w := by
  let out := deduplicateAt I b w width fit prior eq
  have r : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [eq]; exact (filteredRun I b fit).filtered_rep
  have n : (filteredList I).length=prior.value.filteredCount := by
    rw [eq]; exact (filteredRun I b fit).filtered_count.symm
  refine ⟨out.represented _ r n,vertices_rep_extension out.extended _ _ _ r,
    out.count_exact _ r n,out.extended,out.next_eq,out.words_eq,?_⟩
  change out.result.bitOperations≤_
  rw [congrArg fee width]
  exact out.charge

end Ohlc.CanonicalProducer
