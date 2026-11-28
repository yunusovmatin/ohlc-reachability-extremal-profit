import Ohlc.CandidatePreparation
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def CanonicalStart (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) : Prop :=
  let front:=executeCanonical I b fit
  let header:=getIndices front.heap (global_large I b) front.value.1
  let read:=readContext front.heap (global_large I b) header.value.cache
  let a:=(layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c).value
  GenerationInvariant I b c front.heap front.heap read.value a a.total (zeroWord _) ∧
    LayoutSmall (globalWidth I b) a

theorem canonical_start_invariant (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) : CanonicalStart I b fit c := by
  let front:=executeCanonical I b fit
  let header:=getIndices front.heap (global_large I b) front.value.1
  have pe : header.value=front.value.2:=stored_header_reads I b fit
  have cacheRep : CacheRep I front.heap (global_large I b) header.value.cache (buildCache I).value := by
    rw [pe]; exact (canonicalRun I b fit).cache_rep
  let read:=readContext front.heap (global_large I b) header.value.cache
  have ctxRep : ContextRep I front.heap (global_large I b) read.value:=read_context_rep I front.heap (global_large I b) header.value.cache _ cacheRep
  let a:=(layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c).value
  have ae : a=layout (N I) I.critical.length c := by
    change (layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c).value=_
    rw [layout_bits_value,ctxRep.2.2.2,show read.value.parameters.count=N I from congrArg ParameterData.count ctxRep.1]
  have len : a.total=(reference I c).length := by rw [reference_length,ae]; rfl
  have room : front.heap.next+a.total<2^(globalWidth I b) := by
    have r:=front_room_reference I b fit c
    change front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) at r
    rw [len]; omega
  change GenerationInvariant I b c front.heap front.heap read.value a a.total (zeroWord _) ∧ LayoutSmall (globalWidth I b) a
  exact ⟨initial_generation_invariant I b c front.heap read.value ctxRep a ae room,
    stored_layout_small I b c a ae (by omega)⟩

theorem canonical_context_verified (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    let front:=executeCanonical I b fit
    let header:=getIndices front.heap (global_large I b) front.value.1
    ContextRep I front.heap (global_large I b) (readContext front.heap (global_large I b) header.value.cache).value :=
  (canonical_start_invariant I b fit c).1.context

theorem decode_codes_prefix {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (xs : List Code)
    (ptr : Word q) (rep : CodesRep H large ptr xs) (bound : n≤xs.length) :
    decodeCodes H large n ptr=xs.take n := by
  induction n generalizing xs ptr with
  | zero=>rfl
  | succ n ih=>
    cases xs with
    | nil=>simp at bound
    | cons x xs=>
      have h:=codes_head H large ptr x xs rep
      dsimp only [decodeCodes]
      rw [h.1,ih xs _ h.2 (by simp only [List.length_cons] at bound; omega)]
      rfl

theorem prepared_codes_original (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I) :
    CodesRep (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).state.ptr
      (candidatesBits I C c).value := by
  have rep:=(prepareStored I b fit c).codes
  exact Eq.mp (congrArg (fun xs=>CodesRep (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).state.ptr xs) (reference_bits I C c)) rep

theorem prepared_decoded_original (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I) :
    decodeCodes (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).state.remaining
      (prepareStored I b fit c).state.ptr=(candidatesBits I C c).value := by
  rw [(prepareStored I b fit c).count_eq]
  exact (decode_codes_value _ _ _ _ (prepareStored I b fit c).codes).trans (reference_bits I C c)

theorem prepared_all_prefixes (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (n : Nat)
    (bound : n≤(prepareStored I b fit c).state.remaining) :
    decodeCodes (prepareStored I b fit c).state.heap (global_large I b) n (prepareStored I b fit c).state.ptr=
      (reference I c).take n :=
  decode_codes_prefix _ _ n _ _ (prepareStored I b fit c).codes (by rw [←(prepareStored I b fit c).count_eq]; exact bound)

theorem prepared_indices_read (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (getIndices (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).indexRef).value=
      (executeCanonical I b fit).value.2 :=
  (get_indices_value _ _ _ _ (prepareStored I b fit c).index_rep).trans (prepareStored I b fit c).packet_eq

theorem prepared_indices_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (j : Fin 4) :
    (storedIndex (prepareStored I b fit c).packet j).val=
      (Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val := by
  rw [(prepareStored I b fit c).packet_eq]
  exact canonical_index_exact I b fit j

theorem prepared_cache_any (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I) :
    CacheRep I (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).packet.cache C := by
  have eq : (buildCache I).value=C:=cache_value_unique I _ _
  exact Eq.mp (congrArg (fun D=>CacheRep I (prepareStored I b fit c).state.heap (global_large I b) (prepareStored I b fit c).packet.cache D) eq)
    (prepareStored I b fit c).cache_rep

/-- Closed producer and initialisation result. C is a specification-only view;
    prepareStored has no supplied runtime Cache or native candidate-list input. -/
theorem stored_candidate_generation_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I) :
    let p:=prepareStored I b fit c
    CanonicalStart I b fit c ∧
    CodesRep p.state.heap (global_large I b) p.state.ptr (candidatesBits I C c).value ∧
    decodeCodes p.state.heap (global_large I b) p.state.remaining p.state.ptr=(candidatesBits I C c).value ∧
    (∀n,∀h:n≤p.state.remaining,decodeCodes p.state.heap (global_large I b) n p.state.ptr=(reference I c).take n) ∧
    p.state.remaining=(reference I c).length ∧
    PairRep p.state.heap p.state.refs p.dimension (Scatter.empty p.packet.count.val) ∧
    p.packet.count.val=(Bridge.vertices I).length ∧
    CacheRep I p.state.heap (global_large I b) p.packet.cache C ∧
    VerticesRep p.state.heap (global_large I b) p.packet.vertices (Bridge.vertices I) ∧
    IndexNode p.state.heap (global_large I b) p.indexRef p.packet ∧
    (∀j : Fin 4,(storedIndex p.packet j).val=(Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val) ∧
    Extension (executeCanonical I b fit).heap p.state.heap ∧
    p.state.heap.next=(executeCanonical I b fit).heap.next+(reference I c).length+3 ∧
    p.state.heap.allocatedWords=(executeCanonical I b fit).heap.allocatedWords+11*(reference I c).length+4*p.packet.count.val+6 ∧
    p.state.heap.next≤2000*(N I+1)^3 ∧ p.state.heap.next<2^(globalWidth I b) ∧
    p.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    p.cost≤400000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let p:=prepareStored I b fit c
  exact ⟨canonical_start_invariant I b fit c,prepared_codes_original I b fit c C,prepared_decoded_original I b fit c C,
    prepared_all_prefixes I b fit c,p.count_eq,p.matrices,p.vertex_count,prepared_cache_any I b fit c C,p.vertices_rep,p.index_rep,
    prepared_indices_exact I b fit c,p.extended,p.next_eq,p.words_eq,p.next_le,by change p.state.heap.next<2^(globalWidth I b); have q:=p.state.capacity; omega,p.words_le,p.charge⟩

theorem prepared_allocated_bits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (prepareStored I b fit c).state.heap.allocatedWords*globalWidth I b≤1440000*(N I+1)^3*combinedWidth I b := by
  have bnd:=Nat.mul_le_mul (prepareStored I b fit c).words_le (global_width_linear I b)
  have eq : (18000*(N I+1)^3)*(80*combinedWidth I b)=1440000*(N I+1)^3*combinedWidth I b := by
    calc
      _=(18000*80)*(N I+1)^3*combinedWidth I b := by ac_rfl
      _=_ := rfl
  rw [eq] at bnd; exact bnd

end CandidateArena
end Ohlc
