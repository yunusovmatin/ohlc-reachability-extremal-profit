import PostShape.Graph
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.PostShape
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass StoredNodes
open Continuation CompleteVerifier CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices graphInput actualOrder

/-- The existing node consumer with its runtime header projection made
    explicit. No decoded packet or payload list is constructed. -/
def nodeWithGraph (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (hdr : QueryHeader (globalWidth I b+1)) (dimension : hdr.dimension.val=(Bridge.vertices I).length)
    (backed : base+15+22*headerCount hdr≤x.words.size)
    (space : 22*headerCount hdr+2<2^(globalWidth I b+1))
    (q : Nat) (width : q=globalWidth I b)
    (g : GraphInput I b fit (TenStore.componentAt id))
    (geq : g=graphInput I b fit (TenStore.componentAt id) (TenStore.signAt id)) : BitWork Progress := by
  let w := q+1
  let h : QueryHeader w := cast (congrArg (fun v => QueryHeader (v+1)) width.symm) hdr
  let data : External w := cast (congrArg (fun v => External (v+1)) width.symm) x
  let large : 12<2^q := by rw [width]; exact global_large I b
  let wire : 12<2^w := widened_large large
  let extentBound : 22*headerCount h+2<2^w := by subst q; exact space
  let out := copyQuery data base h (by subst q; exact backed) extentBound wire
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let head : Heap q := cast (congrArg Heap width.symm) g.order.heap
  let sorted : Word q := cast (congrArg Word width.symm) g.order.value
  let ranks : Word q := cast (congrArg Word width.symm) g.ranks
  let cand : Heap q := cast (congrArg Heap width.symm) g.candidates.state.heap
  let idx : Word q := cast (congrArg Word width.symm) g.candidates.indexRef
  let code : Word q := cast (congrArg Word width.symm) g.candidates.state.ptr
  let n₀ := h.dimension.val
  let same : n₀=(Bridge.vertices I).length := by subst q; exact dimension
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
    let d := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
    have src : Valid g.order.heap (global_large I b) d g.order.value (Bridge.vertices I).length :=
      Eq.mpr (congrArg (fun (g₀ : GraphInput I b fit (TenStore.componentAt id)) =>
        Valid g₀.order.heap (global_large I b) d g₀.order.value (Bridge.vertices I).length) geq)
        (input_order_valid I b fit c neg)
    exact move same dim₀ d src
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


theorem node_with_graph_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat)
    (hdr : QueryHeader (globalWidth I b+1)) (dimension : hdr.dimension.val=(Bridge.vertices I).length)
    (backed : base+15+22*headerCount hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1))
    (q : Nat) (width : q=globalWidth I b)
    (g : GraphInput I b fit (TenStore.componentAt id))
    (geq : g=graphInput I b fit (TenStore.componentAt id) (TenStore.signAt id)) :
    nodeWithGraph I b fit id x base hdr dimension backed space q width g geq=
      Continuation.nodeAtHeader I b fit id x base hdr dimension backed space q width := by
  subst g
  unfold nodeWithGraph Continuation.nodeAtHeader
  rfl

def configuredNodesAt (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (hdr : QueryHeader (globalWidth I b+1))
    (dimension : hdr.dimension.val=(Bridge.vertices I).length)
    (backed : advance base hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1)) :
    BitWork Progress :=
  let q := configuration I b
  let width := configuration_value I b
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let g := graphInputAt I b q.value width fit c neg
  let r := nodeWithGraph I b fit id x base hdr dimension backed space q.value width g
    (graph_input_at_exact I b q.value width fit c neg)
  ⟨r.value,r.bitOperations+q.bitOperations⟩

theorem configured_nodes_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (hdr : QueryHeader (globalWidth I b+1))
    (dimension : hdr.dimension.val=(Bridge.vertices I).length)
    (backed : advance base hdr≤x.words.size) (space : 22*headerCount hdr+2<2^(globalWidth I b+1)) :
    configuredNodesAt I b fit id x base hdr dimension backed space=
      SingleQuery.configuredHeaderNodes I b fit id x base hdr dimension backed space := by
  unfold configuredNodesAt SingleQuery.configuredHeaderNodes
  dsimp only
  rw [node_with_graph_exact]

end Ohlc.PostShape
