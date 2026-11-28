import Ohlc.CanonicalIndex
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def filteredList (I : Instance) : List Vertex :=
  (Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))

theorem filtered_size (I : Instance) : (filteredList I).length≤32*(N I+1)^2 := by
  have raw : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
  exact Nat.le_trans (List.length_filter_le _ _) raw

theorem filtered_fits (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∀v∈filteredList I,VertexFits (globalWidth I b) v := by
  intro v hv
  exact fields_vertex_fits I b fit v (vertex_candidate_fields I v (List.mem_filter.mp hv).1)

theorem canonical_fits (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v := by
  intro v hv
  exact filtered_fits I b fit v ((Bridge.mem_unique (filteredList I) v).mp hv)

theorem canonical_size (I : Instance) : (Bridge.vertices I).length≤32*(N I+1)^2 := by
  exact Nat.le_trans (Efficient.unique_length (filteredList I)) (filtered_size I)

structure CanonicalRun (I : Instance) (b : Nat) (fit : InputFits I b) where
  result : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b))
  stored : IndexNode result.heap (global_large I b) result.value.1 result.value.2
  represented : VerticesRep result.heap (global_large I b) result.value.2.vertices (Bridge.vertices I)
  count_eq : result.value.2.count.val=(Bridge.vertices I).length
  start_eq : result.value.2.start.val=location I sourceVertex (sourceMem I)
  live_eq : result.value.2.live.val=location I (.terminal .live) (terminalMem I .live)
  nonloss_eq : result.value.2.nonloss.val=location I (.terminal .nonloss) (terminalMem I .nonloss)
  loss_eq : result.value.2.loss.val=location I (.terminal .loss) (terminalMem I .loss)
  cache_eq : result.value.2.cache=(executeVertices I b fit).value.cache
  filtered_eq : result.value.2.filtered=(executeVertices I b fit).value.filtered
  filtered_rep : VerticesRep result.heap (global_large I b) result.value.2.filtered (filteredList I)
  cache_rep : CacheRep I result.heap (global_large I b) result.value.2.cache (buildCache I).value
  extended : Extension (executeVertices I b fit).heap result.heap
  next_exact : result.heap.next=(executeVertices I b fit).heap.next+(Bridge.vertices I).length+1
  words_exact : result.heap.allocatedWords=(executeVertices I b fit).heap.allocatedWords+7*(Bridge.vertices I).length+10
  next_le : result.heap.next≤233*(N I+1)^2
  words_le : result.heap.allocatedWords≤1434*(N I+1)^2
  charge : result.bitOperations≤4000000000000*(N I+1)^4*(combinedWidth I b)^2

def assembleCanonical (I : Instance) (b : Nat) (fit : InputFits I b)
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
  refine ⟨⟨indices.result.value,indices.result.heap,prior.bitOperations+dedup.result.bitOperations+indices.result.bitOperations+40*fee (globalWidth I b)⟩,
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
  · have first : prior.bitOperations≤1000000000000*(N I+1)^3*(combinedWidth I b)^2 := by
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
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul] at d ix df idx gf of ⊢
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

attribute [irreducible] assembleCanonical

def deduplicateInput (I : Instance) (b : Nat) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit) :
    DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount :=
  let pn : prior.value.filteredCount=(filteredList I).length := by rw [prior_eq]; exact (filteredRun I b fit).filtered_count
  let rep : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [prior_eq]; exact (filteredRun I b fit).filtered_rep
  let cursor : VertexCursor prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount :=
    ⟨filteredList I,pn.symm,rep,filtered_fits I b fit⟩
  dedupStored prior.heap (global_large I b) prior.value.filteredCount prior.value.filtered cursor (by
    have a : prior.heap.next≤200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).next_le
    have r:=filtered_size I
    have cap:=vertex_total_capacity I b
    rw [pn]; omega)

attribute [irreducible] deduplicateInput

def finishCanonical (I : Instance) (b : Nat) (fit : InputFits I b)
    (prior : Action (globalWidth I b) (FilteredResult (globalWidth I b))) (prior_eq : prior=executeVertices I b fit)
    (dedup : DedupStage prior.heap (global_large I b) prior.value.filtered prior.value.filteredCount) : CanonicalRun I b fit :=
  let pn : prior.value.filteredCount=(filteredList I).length := by rw [prior_eq]; exact (filteredRun I b fit).filtered_count
  let rep : VerticesRep prior.heap (global_large I b) prior.value.filtered (filteredList I) := by
    rw [prior_eq]; exact (filteredRun I b fit).filtered_rep
  let dn : dedup.result.value.2=(Bridge.vertices I).length := dedup.count_exact _ rep pn.symm
  let indices:=indexStored I b dedup.result.heap dedup.result.value.1 dedup.result.value.2 prior.value.cache prior.value.filtered dn
    (dedup.represented _ rep pn.symm) (canonical_fits I b fit) (by rw [dn]; have size:=canonical_size I; have cap:=vertex_total_capacity I b; omega)
    (by rw [dedup.next_eq,dn]; have a : prior.heap.next≤200*(N I+1)^2 := by rw [prior_eq]; exact (filteredRun I b fit).next_le
        have r:=canonical_size I; have cap:=vertex_total_capacity I b
        have pos:1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
        omega)
  assembleCanonical I b fit prior prior_eq dedup indices

attribute [irreducible] finishCanonical

def canonicalRun (I : Instance) (b : Nat) (fit : InputFits I b) : CanonicalRun I b fit :=
  let prior:=executeVertices I b fit
  let dedup:=deduplicateInput I b fit prior rfl
  finishCanonical I b fit prior rfl dedup

attribute [irreducible] canonicalRun

def executeCanonical (I : Instance) (b : Nat) (fit : InputFits I b) :
    Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)) := (canonicalRun I b fit).result

end CanonicalArena
end Ohlc

