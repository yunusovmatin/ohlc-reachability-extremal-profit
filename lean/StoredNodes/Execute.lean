import StoredNodes.Body
import StoredNodes.GraphInput
import StoredNodes.SharedWidth
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput actualOrder

def selectedStep (I : Instance) (b : Nat) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (order : Action (globalWidth I b) (Word (globalWidth I b)))
    (ok : Valid order.heap (global_large I b)
      (global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I))
      order.value (Bridge.vertices I).length) :
    Cursor (globalWidth I b+1) → BitWork (Option (RefPacket (globalWidth I b+1) × Cursor (globalWidth I b+1))) :=
  let n := (Bridge.vertices I).length
  let dim := global_dimension I b n (CanonicalArena.canonical_size I)
  headerStep order.heap (global_large I b) dim order.value ok
    (Nat.zero_lt_of_lt (Bridge.sourceIndex I).isLt) a.hdr.dimension a.hdr.stages shape.2.1
    (widened_large (global_large I b)) (parsed_capacity a n shape.2.1)

theorem input_order_valid (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    let order := (graphInput I b fit c neg).order
    let n := (Bridge.vertices I).length
    Valid order.heap (global_large I b) (global_dimension I b n (CanonicalArena.canonical_size I)) order.value n := by
  dsimp only
  rw [graph_input_order]
  exact ⟨_,by rw [Efficient.sort_length,List.length_finRange],actual_sorted_zero I b fit c neg⟩

/-- All new word-store consumers share the same measured width scalar. The
    casts only transport representations and disappear in the executable. -/
def atConfiguration (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1))
    (q : Nat) (width : q=globalWidth I b) : BitWork Progress := by
  let w := q+1
  let h : QueryHeader w := cast (congrArg (fun v => QueryHeader (v+1)) width.symm) a.hdr
  let data : External w := cast (congrArg (fun v => External (v+1)) width.symm) x
  let large : 12<2^q := by rw [width]; exact global_large I b
  let wire : 12<2^w := widened_large large
  let extentBound : 22*headerCount h+2<2^w := by subst q; exact space
  let out := copyQuery data base h (by subst q; exact backed) extentBound wire
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let g := graphInput I b fit c neg
  let head : Heap q := cast (congrArg Heap width.symm) g.order.heap
  let sorted : Word q := cast (congrArg Word width.symm) g.order.value
  let ranks : Word q := cast (congrArg Word width.symm) g.ranks
  let cand : Heap q := cast (congrArg Heap width.symm) g.candidates.state.heap
  let idx : Word q := cast (congrArg Word width.symm) g.candidates.indexRef
  let code : Word q := cast (congrArg Word width.symm) g.candidates.state.ptr
  let n₀ := h.dimension.val
  let same : n₀=(Bridge.vertices I).length := by subst q; exact shape.2.1
  let dim₀ : Dimension q n₀ := by
    rw [width,same]
    exact global_dimension I b _ (CanonicalArena.canonical_size I)
  let ok : Valid head large dim₀ sorted n₀ := by
    subst q
    have move {n m : Nat} (eq : n=m)
        (dn : Dimension (globalWidth I b) n) (dm : Dimension (globalWidth I b) m)
        (hm : Valid g.order.heap (global_large I b) dm g.order.value m) :
        Valid g.order.heap (global_large I b) dn g.order.value n := by
      subst m
      exact hm
    exact move same dim₀ _ (input_order_valid I b fit c neg)
  let pos : 0<n₀ := same.symm ▸ Nat.zero_lt_of_lt (Bridge.sourceIndex I).isLt
  let step := nextKey (q:=q) (w:=w) head large dim₀ sorted ok pos h.stages h.dimension.isLt wire
    (by
      have cap := header_extent_width h
      change 22*extent n₀ h.stages.val<_ at cap
      omega)
  let leaf := leafAtWidth (q:=q) I (parserWidth w) cand large idx code g.candidates.state.remaining c true neg
    (by
      subst q
      exact ⟨(Preparation.buildCache I).value,
        (header_specs I b g.candidates.state.heap g.candidates.indexRef (candidate_ready I b fit c g.candidates)).2.1⟩)
  let r := body h.dimension.val h.stages.val g.candles (headerCount h) out.heap out.value extentBound
    wire head ranks dim₀ leaf step
  exact ⟨r.value,out.bitOperations+(g.charge+r.bitOperations+128*fee (parserWidth w))+16*fee (parserWidth w)⟩

def fromPhysical (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a)
    (backed : base+15+22*headerCount a.hdr≤x.words.size)
    (space : 22*headerCount a.hdr+2<2^(globalWidth I b+1)) : BitWork Progress :=
  atConfiguration I b fit id x base a shape backed space (globalWidth I b) rfl

end Ohlc.StoredNodes

