import SingleQuery
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation

/-- The checker uses the width of the supplied encoded store. The relation to
    the instance's original width is used only in proofs by the caller. -/
def checkAt {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q)
    (header ptr : Word q) (c : Component) (pad : Bool)
    (ready : ∃ C : Cache I, CacheRep I H large (getIndices H large header).value.cache C) :
    Action q (EdgeData × Word q) :=
  let p := getIndices H large header
  let out := StoredEager.run I H large p.value.cache ptr c pad ready
  ⟨out.value,H,p.bitOperations+out.bitOperations+8*fee q⟩

theorem check_at_exact (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (c : Component) (pad : Bool)
    (ready : HeaderReady I b H header) :
    checkAt I H (global_large I b) header ptr c pad
      ⟨(buildCache I).value,(header_specs I b H header ready).2.1⟩ =
      StoredPreparation.checked I b H header ptr c pad ready := rfl

/-- Both legal and rejected candidates go through the same stored eager
    checker. All encoding and endpoint searches take the supplied width. -/
def compileAt {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q)
    (header ptr : Word q) (c : Component) (pad neg : Bool)
    (ready : ∃ C : Cache I, CacheRep I H large (getIndices H large header).value.cache C)
    (range : ∀ x i,(lookupStored H large (getIndices H large header).value.count.val
      (getIndices H large header).value.vertices x).value=some i → i<2^q)
    (gain : Fits q (.finite (signBits (q:=q) neg (checkAt I H large header ptr c pad ready).value.1.gain).value)) :
    BitWork (Compiled q) :=
  let p := getIndices H large header
  let e := checkAt I H large header ptr c pad ready
  if e.value.1.allowed then
    let s := seek H large p.value.count.val p.value.vertices e.value.1.origin (range _)
    let t := seek H large p.value.count.val p.value.vertices e.value.1.destination (range _)
    let signed := signBits (q:=q) neg e.value.1.gain
    let wire := encodeIntegerBits (by omega) signed.value gain
    let opcode : Word q := ⟨if e.value.1.units==0 then 1 else 2,by split <;> omega⟩
    ⟨⟨⟨opcode,s.value,t.value,wire.value.tag,wire.value.payload,zeroWord q⟩,e.value.2,p.value.count⟩,
      p.bitOperations+e.bitOperations+s.bitOperations+t.bitOperations+signed.bitOperations+wire.bitOperations+48*fee q⟩
  else
    ⟨⟨emptyPacket q,e.value.2,p.value.count⟩,p.bitOperations+e.bitOperations+48*fee q⟩

def compileCached (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    BitWork (Compiled (globalWidth I b)) :=
  let M := cast (congrArg Heap same.symm) H
  let hd := cast (congrArg Word same.symm) header
  let pt := cast (congrArg Word same.symm) ptr
  let large : 12<2^w := same.symm ▸ global_large I b
  let cache : ∃ C : Cache I, CacheRep I M large (getIndices M large hd).value.cache C := by
    subst w
    exact ⟨(buildCache I).value,(header_specs I b H header ready.1).2.1⟩
  let out := compileAt I M large hd pt c pad neg cache
    (by subst w; exact lookup_range I b H header ready.1)
    (by subst w; exact checked_signed_fits I b fit H header ptr c pad neg ready)
  cast (congrArg (fun q=>BitWork (Compiled q)) same) out

theorem compile_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    compileCached I b fit w same H header ptr c pad neg ready =
      compilePacket I b fit H header ptr c pad neg ready := by
  subst w
  rfl

def applyCached (I : Instance) (b : Nat) (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    {n : Nat} (dim : Dimension (globalWidth I b) n) (room : H.next+3<2^(globalWidth I b))
    (packet : BitWork (Compiled (globalWidth I b))) :
    Action (globalWidth I b) (Matrices (globalWidth I b) × Word (globalWidth I b)) :=
  let M := cast (congrArg Heap same.symm) H
  let r := cast (congrArg Matrices same.symm) refs
  let d := cast (congrArg (fun q=>Dimension q n) same.symm) dim
  let p := cast (congrArg (fun q=>BitWork (Compiled q)) same.symm) packet
  let out := applyCompiled M (same.symm ▸ global_large I b) r d (by subst w;exact room) p
  cast (congrArg (fun q=>Action q (Matrices q × Word q)) same) out

theorem apply_cached_exact (I : Instance) (b : Nat) (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    {n : Nat} (dim : Dimension (globalWidth I b) n) (room : H.next+3<2^(globalWidth I b))
    (packet : BitWork (Compiled (globalWidth I b))) :
    applyCached I b w same H refs dim room packet = applyCompiled H (global_large I b) refs dim room packet := by
  subst w
  rfl

def consumeCached (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Matrices (globalWidth I b)) {n : Nat} (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    Action (globalWidth I b) (Matrices (globalWidth I b) × Word (globalWidth I b)) :=
  applyCached I b w same H refs dim room (compileCached I b fit w same H header ptr c pad neg ready)

theorem consume_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Matrices (globalWidth I b)) {n : Nat} (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    consumeCached I b fit w same H header ptr refs dim c pad neg ready room =
      consume I b fit H header ptr refs n dim c pad neg ready room := by
  unfold consumeCached consume
  rw [apply_cached_exact,compile_cached_exact]

end Ohlc.ChargedGraph

