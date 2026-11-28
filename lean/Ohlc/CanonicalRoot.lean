import Ohlc.CanonicalSuffix
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def wanted (j : Fin 4) : Vertex :=
  match j.val with | 0=>sourceVertex | 1=>.terminal .live | 2=>.terminal .nonloss | _=>.terminal .loss

def storedIndex {q : Nat} (p : IndexPacket q) (j : Fin 4) : Word q :=
  match j.val with | 0=>p.start | 1=>p.live | 2=>p.nonloss | _=>p.loss

theorem wanted_mem (I : Instance) (j : Fin 4) : wanted j∈Bridge.vertices I := by
  rcases j with ⟨n,lt⟩
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases cases with eq|eq|eq|eq <;> subst n
  · exact sourceMem I
  · exact terminalMem I .live
  · exact terminalMem I .nonloss
  · exact terminalMem I .loss

theorem canonical_index_exact (I : Instance) (b : Nat) (fit : InputFits I b) (j : Fin 4) :
    (storedIndex (executeCanonical I b fit).value.2 j).val=
      (Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val := by
  let r:=canonicalRun I b fit
  have eq : (storedIndex r.result.value.2 j).val=location I (wanted j) (wanted_mem I j) := by
    rcases j with ⟨n,lt⟩
    have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
    rcases cases with eq|eq|eq|eq <;> subst n
    · exact r.start_eq
    · exact r.live_eq
    · exact r.nonloss_eq
    · exact r.loss_eq
  exact eq.trans (location_exact I _ _)

theorem canonical_indices_root (I : Instance) (b : Nat) (fit : InputFits I b) (j : Fin 4) :
    let r:=executeCanonical I b fit
    let i:=(storedIndex r.value.2 j).val
    i<(Bridge.vertices I).length ∧ (Bridge.vertices I)[i]'(by dsimp only [i,r]; rw [canonical_index_exact]; exact (Bridge.locate _ _ _).isLt)=wanted j ∧
    (lookupStored r.heap (global_large I b) r.value.2.count.val r.value.2.vertices (wanted j)).value=some i ∧
    i=(GraphBit.lookupBits I b (Bridge.vertices I) (wanted j) (wanted_mem I j)).value.val := by
  let run:=canonicalRun I b fit
  have eq:=canonical_index_exact I b fit j
  have retrieval:=Bridge.locate_value (Bridge.vertices I) (wanted j) (wanted_mem I j)
  dsimp only
  refine ⟨by rw [eq]; exact (Bridge.locate _ _ _).isLt,?_,?_,?_⟩
  · simpa only [eq] using retrieval
  · change (lookupStored run.result.heap (global_large I b) run.result.value.2.count.val run.result.value.2.vertices (wanted j)).value=_
    rw [run.count_eq]
    exact (lookup_stored_exact _ _ _ _ run.represented _ (wanted_mem I j)).trans (congrArg some eq.symm)
  · rw [GraphBit.lookup_bits_value,lookup_work_value]; exact eq

theorem canonical_values_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    (inspectVertices (executeCanonical I b fit).heap (global_large I b) (executeCanonical I b fit).value.2.count.val
      (executeCanonical I b fit).value.2.vertices).value=Bridge.vertices I := by
  dsimp only [executeCanonical]
  rw [(canonicalRun I b fit).count_eq]
  exact inspect_vertices_exact _ _ _ _ (canonicalRun I b fit).represented

theorem canonical_indexed_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    (inspectVertices (executeCanonical I b fit).heap (global_large I b) (executeCanonical I b fit).value.2.count.val
      (executeCanonical I b fit).value.2.vertices).value=(GraphBit.indexedVertices I b (buildCache I).value).value := by
  rw [canonical_values_exact,indexed_vertices_agree]

theorem canonical_capacity (I : Instance) (b : Nat) (fit : InputFits I b) :
    (executeCanonical I b fit).heap.next<2^(globalWidth I b) ∧
    (executeCanonical I b fit).heap.allocatedWords<2^(globalWidth I b) := by
  let r:=canonicalRun I b fit
  have a:=r.next_le; have w:=r.words_le
  have cap:=global_cubic_capacity I b
  have grow : (N I+1)^2≤(N I+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  change r.result.heap.next<2^(globalWidth I b) ∧ r.result.heap.allocatedWords<2^(globalWidth I b)
  constructor <;> omega

/-- Closed production root: the decoder in the statement is an inspection
    specification. Production returns the stored header and never decodes a list. -/
theorem stored_canonical_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    let r:=executeCanonical I b fit
    IndexNode r.heap (global_large I b) r.value.1 r.value.2 ∧
    VerticesRep r.heap (global_large I b) r.value.2.vertices (Bridge.vertices I) ∧
    (inspectVertices r.heap (global_large I b) r.value.2.count.val r.value.2.vertices).value=Bridge.vertices I ∧
    (inspectVertices r.heap (global_large I b) r.value.2.count.val r.value.2.vertices).value=(GraphBit.indexedVertices I b (buildCache I).value).value ∧
    (Bridge.vertices I).Nodup ∧
    (∀v,v∈Bridge.vertices I ↔ vertexValid I v) ∧
    (∀j : Fin 4,(storedIndex r.value.2 j).val=(Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val) ∧
    CacheRep I r.heap (global_large I b) r.value.2.cache (buildCache I).value ∧
    VerticesRep r.heap (global_large I b) r.value.2.filtered (filteredList I) ∧
    Extension (executeVertices I b fit).heap r.heap ∧
    r.heap.next=(executeVertices I b fit).heap.next+(Bridge.vertices I).length+1 ∧
    r.heap.allocatedWords=(executeVertices I b fit).heap.allocatedWords+7*(Bridge.vertices I).length+10 ∧
    r.heap.next≤233*(N I+1)^2 ∧ r.heap.allocatedWords≤1434*(N I+1)^2 ∧
    r.heap.next<2^(globalWidth I b) ∧ r.heap.allocatedWords<2^(globalWidth I b) ∧
    r.bitOperations≤4000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let run:=canonicalRun I b fit
  exact ⟨run.stored,run.represented,canonical_values_exact I b fit,canonical_indexed_exact I b fit,
    Bridge.unique_nodup _,Bridge.vertex_mem I,canonical_index_exact I b fit,run.cache_rep,run.filtered_rep,
    run.extended,run.next_exact,run.words_exact,run.next_le,run.words_le,
    (canonical_capacity I b fit).1,(canonical_capacity I b fit).2,run.charge⟩

theorem stored_header_reads (I : Instance) (b : Nat) (fit : InputFits I b) :
    (getIndices (executeCanonical I b fit).heap (global_large I b) (executeCanonical I b fit).value.1).value=
      (executeCanonical I b fit).value.2 := get_indices_value _ _ _ _ (canonicalRun I b fit).stored

theorem canonical_last_occurrence (I : Instance) (b : Nat) (fit : InputFits I b) (pref suffix : List Vertex)
    (v : Vertex) (eq : filteredList I=pref++v::suffix) (later : v∈suffix) :
    (inspectVertices (executeCanonical I b fit).heap (global_large I b) (executeCanonical I b fit).value.2.count.val
      (executeCanonical I b fit).value.2.vertices).value=Bridge.unique (pref++suffix) := by
  rw [canonical_values_exact]
  change Bridge.unique (filteredList I)=_
  rw [eq]; exact unique_erase_earlier pref suffix v later

end CanonicalArena
end Ohlc

