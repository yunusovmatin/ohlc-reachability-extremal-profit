import CanonicalProducer.Index
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.CanonicalProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena
def assembleCanonicalAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount)
    (indices : IndexRun I b dedup.result.heap dedup.result.value.1 dedup.result.value.2 prior.value.cache prior.value.filtered) :
    CanonicalRun I b fit := by
  have pr : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [prior_eq]; exact (filteredRun I b fit).filtered_rep
  have pn : prior.value.filteredCount=(filteredList I).length := by rw [prior_eq]; exact (filteredRun I b fit).filtered_count
  have dr:=dedup.represented _ pr pn.symm
  have dn : dedup.result.value.2=(Bridge.vertices I).length := dedup.count_exact _ pr pn.symm
  have ext:=@extension_trans (globalWidth I b) prior.heap dedup.result.heap indices.result.heap dedup.extended indices.extended
  have size:=canonical_size I
  have baseN : prior.heap.next≤200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).next_le
  have baseW : prior.heap.allocatedWords≤1200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).words_le
  have unit : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  refine ⟨⟨indices.result.value,indices.result.heap,prior.bitOperations+dedup.result.bitOperations+indices.result.bitOperations+40*fee w⟩,
    indices.stored,?_,indices.count_eq.trans dn,indices.start_eq,indices.live_eq,indices.nonloss_eq,indices.loss_eq,
    indices.cache_eq.trans (congrArg (fun a=>a.value.cache) prior_eq),
    indices.filtered_eq.trans (congrArg (fun a=>a.value.filtered) prior_eq),?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [indices.list_eq]; exact vertices_rep_extension indices.extended (global_large I b) _ _ dr
  · rw [indices.filtered_eq]; exact vertices_rep_extension ext (global_large I b) _ _ pr
  · rw [indices.cache_eq]
    have cr : CacheRep I prior.heap (global_large I b) prior.value.cache (buildCache I).value := by
      rw [prior_eq]; exact (filteredRun I b fit).cache_rep
    exact cache_rep_extension I ext (global_large I b) _ _ cr
  · exact Eq.mp (congrArg (fun J=>Extension J indices.result.heap) (congrArg (fun a=>a.heap) prior_eq)) ext
  · rw [indices.next_eq,dedup.next_eq,dn,prior_eq]
  · rw [indices.words_eq,dedup.words_eq,dn,prior_eq]
  · rw [indices.next_eq,dedup.next_eq,dn]; omega
  · rw [indices.words_eq,dedup.words_eq,dn]; omega
  · rw [congrArg fee width]
    have first : prior.bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 := by
      rw [prior_eq]; exact (filteredRun I b fit).charge
    have d:=dedup.charge
    have ix:=indices.charge
    have rBound : prior.value.filteredCount≤32*(N I+1)^2 := by rw [pn]; exact filtered_size I
    have square:=Nat.pow_le_pow_left rBound 2
    have norm : (32*(N I+1)^2)^2=1024*(N I+1)^4 := by
      rw [Nat.mul_pow,←Nat.pow_mul]
    rw [norm] at square
    have df:=Nat.mul_le_mul_right (fee (globalWidth I b))
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 50 square) (Nat.mul_le_mul_left 150 rBound)) (Nat.le_refl 4))
    have outBound : dedup.result.value.2≤32*(N I+1)^2 := Nat.le_trans (Nat.le_of_eq dn) size
    have idx:=Nat.mul_le_mul_right (fee (globalWidth I b)) (Nat.add_le_add (Nat.mul_le_mul_left 200 outBound) (Nat.le_refl 100))
    have grow : (N I+1)^2≤(N I+1)^4:=Nat.pow_le_pow_right (by omega) (by decide)
    have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
    have gf:=Nat.mul_le_mul_right (fee (globalWidth I b)) grow
    have of:=Nat.mul_le_mul_right (fee (globalWidth I b)) one
    have tailCost : dedup.result.bitOperations+indices.result.bitOperations+40*fee (globalWidth I b)≤64000*(N I+1)^4*fee (globalWidth I b) := by
      simp only [Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at d ix df idx gf of ⊢
      omega
    have feeBound:=Nat.mul_le_mul_left (64000*(N I+1)^4) (global_fee_linear I b)
    have fn : (64000*(N I+1)^4)*(16000000*(combinedWidth I b)^2)=1024000000000*(N I+1)^4*(combinedWidth I b)^2 := by
      calc
        _=(64000*16000000)*(N I+1)^4*(combinedWidth I b)^2 := by ac_rfl
        _=_ := rfl
    rw [fn] at feeBound
    have wide:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 1000000000000
      (Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 3≤4 by decide)))
    simp only [Nat.mul_assoc] at tailCost feeBound first wide ⊢
    omega

def finishCanonicalAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount) : CanonicalRun I b fit :=
  let pn : prior.value.filteredCount=(filteredList I).length := by rw [prior_eq]; exact (filteredRun I b fit).filtered_count
  let rep : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [prior_eq]; exact (filteredRun I b fit).filtered_rep
  let dn : dedup.result.value.2=(Bridge.vertices I).length := dedup.count_exact _ rep pn.symm
  let indices:=indexAt I b w width dedup.result.heap dedup.result.value.1 dedup.result.value.2 prior.value.cache prior.value.filtered dn
    (dedup.represented _ rep pn.symm) (canonical_fits I b fit) (by rw [dn]; have size:=canonical_size I; have cap:=vertex_total_capacity I b; omega)
    (by rw [dedup.next_eq,dn]; have a : prior.heap.next≤200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).next_le
        have r:=canonical_size I; have cap:=vertex_total_capacity I b
        have pos:1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
        omega)
  assembleCanonicalAt I b w width fit prior prior_eq dedup indices

theorem assemble_canonical_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount)
    (indices : IndexRun I b dedup.result.heap dedup.result.value.1 dedup.result.value.2 prior.value.cache prior.value.filtered) :
    
    assembleCanonicalAt I b w width fit prior prior_eq dedup indices=
      assembleCanonical I b fit prior prior_eq dedup indices := by
  subst w
  unfold assembleCanonicalAt assembleCanonical
  rfl


theorem finish_canonical_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount) : 
    finishCanonicalAt I b w width fit prior prior_eq dedup=
      finishCanonical I b fit prior prior_eq dedup := by
  subst w
  unfold finishCanonicalAt finishCanonical
  simp only [assemble_canonical_at_exact,index_at_exact]


def canonicalAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) : CanonicalRun I b fit :=
  let p := RawFilter.verticesAt I b fit w width
  let eq := RawFilter.vertices_at_exact I b fit w width
  finishCanonicalAt I b w width fit p eq (deduplicateAt I b w width fit p eq)

theorem canonical_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) : canonicalAt I b w width fit=canonicalRun I b fit := by
  unfold canonicalAt canonicalRun
  simp only [finish_canonical_at_exact,deduplicate_at_exact]
  have agree (p : Action (globalWidth I b) (FilteredResult (globalWidth I b)))
      (eq : p=executeVertices I b fit) :
      finishCanonical I b fit p eq (deduplicateInput I b fit p eq)=
      finishCanonical I b fit (executeVertices I b fit) rfl
        (deduplicateInput I b fit (executeVertices I b fit) rfl) := by
    subst p
    rfl
  exact agree _ (RawFilter.vertices_at_exact I b fit w width)

end Ohlc.CanonicalProducer
