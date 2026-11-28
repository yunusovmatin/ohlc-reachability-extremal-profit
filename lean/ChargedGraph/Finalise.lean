import ChargedGraph.Loop
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation

def ranksAt {q : Nat} (H : Heap q) (large : 12<2^q) (header : Word q)
    (space : (getIndices H large header).value.count.val+2<2^q)
    (room : H.next+2<2^q)
    (fits : ∀ i : Fin (getIndices H large header).value.count.val,
      let p := (getIndices H large header).value
      let ctx := (readContext H large p.cache).value
      (rankScalar q ctx.parameters.count (vertexAt H large p.vertices i.val).value).value<2^q) :
    Action q (Word q) :=
  let p := getIndices H large header
  let ctx := readContext H large p.value.cache
  let source := allocate H ⟨3,by omega⟩ p.value.count.val space (by omega) fun i =>
    let v := vertexAt H large p.value.vertices i.val
    boundedLabel (rankScalar q ctx.value.parameters.count v.value) (fits i) v.bitOperations
  let packed := packStoredRanks source.heap (by omega) source.value p.value.count.val space (by
    dsimp only [source]
    rw [allocate_next]
    omega)
  ⟨packed.value,packed.heap,p.bitOperations+
    (p.bitOperations+ctx.bitOperations+source.bitOperations+32*fee q)+packed.bitOperations+32*fee q⟩

theorem rank_encoding_fits (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (i : Fin (getIndices H (global_large I b) header).value.count.val) :
    let p := (getIndices H (global_large I b) header).value
    let ctx := (readContext H (global_large I b) p.cache).value
    (rankScalar (globalWidth I b) ctx.parameters.count
      (vertexAt H (global_large I b) p.vertices i.val).value).value<2^(globalWidth I b) := by
  dsimp only
  let p := (getIndices H (global_large I b) header).value
  have h := header_specs I b H header ready
  have ilt : i.val<(Bridge.vertices I).length := h.1 ▸ i.isLt
  have ve := vertex_at_value H (global_large I b) (Bridge.vertices I) p.vertices h.2.2 i.val ilt
  have eq := rank_scalar_value I (globalWidth I b) _ (rank_context_count I b H header ready)
    (vertexAt H (global_large I b) p.vertices i.val).value
  change _<_
  rw [eq,ve]
  have vb := (Preparation1A.vertices_bound I b fit (buildCache I).value (Bridge.vertices I) rfl)
    _ (List.getElem_mem ilt)
  have small := rank_value_bound I (buildCache I).value (Bridge.vertices I)[i.val] ⟨2^b,vb⟩
  have cap := double_count_capacity I b
  omega

def ranksCached (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let M := cast (congrArg Heap same.symm) H
  let hd := cast (congrArg Word same.symm) header
  let large : 12<2^w := same.symm ▸ global_large I b
  let r := ranksAt M large hd (by subst w;exact rank_header_space I b H header ready)
    (by subst w;exact room) (by subst w;exact rank_encoding_fits I b fit H header ready)
  cast (congrArg (fun q=>Action q (Word q)) same) r

theorem ranks_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (room : H.next+2<2^(globalWidth I b)) :
    ranksCached I b fit w same H header ready room=ranks I b fit H header ready room := by
  subst w
  rfl

def assembleAt {q : Nat} (H : Heap q) (header : Word q) (refs : Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (large : 12<2^q) (space : 14<2^q) (room : H.next+1<2^q) :
    Action q (Word q) :=
  let p := getIndices H large header
  let f := fieldsFrom large p.value header refs labels c pad neg
  let r := store H space f room
  ⟨r.value,r.heap,p.bitOperations+r.bitOperations+32*fee q⟩

def assembleCached (I : Instance) (b w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Matrices (globalWidth I b)) (labels : Word (globalWidth I b)) (c : Component) (pad neg : Bool)
    (room : H.next+1<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let out := assembleAt (cast (congrArg Heap same.symm) H)
    (cast (congrArg Word same.symm) header) (cast (congrArg Matrices same.symm) refs)
    (cast (congrArg Word same.symm) labels) c pad neg (same.symm ▸ global_large I b)
    (same.symm ▸ record_space I b) (by subst w;exact room)
  cast (congrArg (fun q=>Action q (Word q)) same) out

theorem assemble_cached_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Matrices (globalWidth I b)) (labels : Word (globalWidth I b)) (c : Component) (pad neg : Bool)
    (room : H.next+1<2^(globalWidth I b)) :
    assembleCached I b w same H header refs labels c pad neg room=assemble I b H header refs labels c pad neg room := by
  subst w
  rfl

end Ohlc.ChargedGraph

