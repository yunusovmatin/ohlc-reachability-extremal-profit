import Ohlc.IntegrationConnected
set_option autoImplicit false
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

theorem connected_index_reads (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    let run:=executeConnected I b fit C c pad neg vs agree
    (getIndices run.result.state.heap (global_large I b) run.indexRef).value=run.packet :=
  get_indices_value _ _ _ _ (executeConnected I b fit C c pad neg vs agree).index_rep

theorem connected_index_retrieval (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) (j : Fin 4) :
    let run:=executeConnected I b fit C c pad neg vs agree
    ∃idx : Fin vs.length,idx.val=(storedIndex run.packet j).val ∧ vs[idx.val]=wanted j := by
  let run:=executeConnected I b fit C c pad neg vs agree
  have eq:=run.indices_exact j
  have bound : (storedIndex run.packet j).val<vs.length := by
    rw [eq,agree]; exact (Bridge.locate _ _ _).isLt
  refine ⟨⟨(storedIndex run.packet j).val,bound⟩,rfl,?_⟩
  have ret:=Bridge.locate_value (Bridge.vertices I) (wanted j) (wanted_mem I j)
  simpa only [agree,eq] using ret

theorem connected_decoded_matrices (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    let run:=executeConnected I b fit C c pad neg vs agree
    matrixValue run.result.state.heap run.result.state.refs.zero (global_dimension I b vs.length (supplied_vertices_size I vs agree))=
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value.zero ∧
    matrixValue run.result.state.heap run.result.state.refs.one (global_dimension I b vs.length (supplied_vertices_size I vs agree))=
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value.one :=
  pair_decoded _ _ _ _ (executeConnected I b fit C c pad neg vs agree).matrices

theorem connected_preserves_every_old_word (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (a : Word (globalWidth I b)) (live : a.val<(executeCanonical I b fit).heap.next) :
    ∀o,(executeConnected I b fit C c pad neg vs agree).result.state.heap.memory a o=(executeCanonical I b fit).heap.memory a o :=
  (executeConnected I b fit C c pad neg vs agree).extended.frame a live

/-- Every allocation along an extending trace starts outside the input heap's
    occupied segment interval; this is the preserved allocator's actual ID. -/
theorem allocation_after_existing_heap {q : Nat} (H J : Heap q) (ext : Extension H J)
    (tag : Word q) (n : Nat) (space : n+2<2^q) (room : J.next+1<2^q)
    (f : Fin n → BitWork (Word q)) :
    H.next≤(allocate J tag n space room f).value.val ∧
    (∀old : Word q,old.val<H.next → old≠(allocate J tag n space room f).value) := by
  rw [allocate_id]
  refine ⟨ext.next,?_⟩
  intro old live eq
  have a:=congrArg Fin.val eq
  rw [allocate_id] at a
  have b:=ext.next
  omega

/-- Integration only: C and vs are explicit supplied typed runtime values.
    No claim of arena-backed candidate production/checker lookup is made. -/
theorem canonical_stored_loop_integration (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    let run:=executeConnected I b fit C c pad neg vs agree
    PairRep run.result.state.heap run.result.state.refs
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value ∧
    CodesRep run.result.state.heap (global_large I b) run.result.firstCode (candidatesBits I C c).value ∧
    run.result.state.ptr=zeroWord (globalWidth I b) ∧ run.result.state.remaining=0 ∧
    Extension (executeCanonical I b fit).heap run.result.state.heap ∧
    IndexNode run.result.state.heap (global_large I b) run.indexRef run.packet ∧
    CacheRep I run.result.state.heap (global_large I b) run.packet.cache C ∧
    VerticesRep run.result.state.heap (global_large I b) run.packet.vertices vs ∧
    VerticesRep run.result.state.heap (global_large I b) run.packet.filtered (filteredList I) ∧
    run.indexRef=(executeCanonical I b fit).value.1 ∧ run.packet=(executeCanonical I b fit).value.2 ∧
    (∀j : Fin 4,(storedIndex run.packet j).val=(Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val) ∧
    run.result.state.refs.zero.val<run.result.state.heap.next ∧ run.result.state.refs.one.val<run.result.state.heap.next ∧
    run.result.state.heap.next≤6000*(N I+1)^3 ∧ run.result.state.heap.next<2^(globalWidth I b) ∧
    run.result.state.heap.allocatedWords≤170000*(N I+1)^5 ∧
    run.cost≤50000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let run:=executeConnected I b fit C c pad neg vs agree
  exact ⟨run.matrices,run.codes,run.empty.1,run.empty.2,run.extended,run.index_rep,run.cache_rep,run.vertices_rep,
    run.filtered_rep,run.index_eq,run.packet_eq,run.indices_exact,run.matrices.zero.live,run.matrices.one.live,
    run.next_le,run.capacity,run.words_le,run.charge⟩

theorem connected_allocated_bits (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (executeConnected I b fit C c pad neg vs agree).result.state.heap.allocatedWords*globalWidth I b≤
      13600000*(N I+1)^5*combinedWidth I b := by
  have p:=Nat.mul_le_mul (executeConnected I b fit C c pad neg vs agree).words_le (global_width_linear I b)
  have norm : (170000*(N I+1)^5)*(80*combinedWidth I b)=13600000*(N I+1)^5*combinedWidth I b := by
    calc
      _=(170000*80)*(N I+1)^5*combinedWidth I b := by ac_rfl
      _=_ := rfl
  rw [norm] at p; exact p

end Integration
end Ohlc
