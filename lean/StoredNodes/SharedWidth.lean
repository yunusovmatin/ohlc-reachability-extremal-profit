import StoredNodes.Leaf
set_option autoImplicit false
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Preparation StoredPreparation CanonicalArena

/-- Supply the configured store width to repeated reads and comparisons.
    The checker needs no candle-tape scan to obtain it for each leaf. -/
def checkedAtWidth (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (header ptr : Word q)
    (c : Component) (pad : Bool)
    (ready : ∃ C : Cache I, CacheArena.CacheRep I H large (getIndices H large header).value.cache C) :
    Action q (EdgeData × Word q) :=
  let p := getIndices H large header
  let run := StoredEager.run I H large p.value.cache ptr c pad ready
  ⟨run.value,H,p.bitOperations+run.bitOperations+8*fee q⟩

def leafAtWidth (I : Instance) {q : Nat} (width : Nat) (H : Heap q) (large : 12<2^q)
    (header ptr : Word q) (m : Nat) (c : Component) (pad neg : Bool)
    (ready : ∃ C : Cache I, CacheArena.CacheRep I H large (getIndices H large header).value.cache C)
    (e : Code) (u v count : Nat) (gain : Int) : BitWork Bool :=
  let found := seekCode H large width e m ptr 0
  match found.value with
  | none => ⟨false,found.bitOperations+16*fee width⟩
  | some hit =>
    let edge := checkedAtWidth I H large header hit c pad ready
    let h := getIndices H large header
    let x := StoredPreparation.vertexAt H large h.value.vertices u
    let y := StoredPreparation.vertexAt H large h.value.vertices v
    ⟨edge.value.1.allowed && decide (x.value=edge.value.1.origin ∧ y.value=edge.value.1.destination ∧
      edge.value.1.units=count ∧ gain=Bridge.sign neg edge.value.1.gain),
      found.bitOperations+edge.bitOperations+h.bitOperations+x.bitOperations+y.bitOperations+128*fee width⟩

theorem leaf_width_exact (I : Instance) (b width : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (m : Nat) (c : Component) (pad neg : Bool)
    (ready : HeaderReady I b H header) :
    leafAtWidth I width H (global_large I b) header ptr m c pad neg
      ⟨(buildCache I).value,(header_specs I b H header ready).2.1⟩=
    storedLeaf I b width H header ptr m c pad neg ready := by
  funext e u v count gain
  unfold leafAtWidth storedLeaf checkedAtWidth StoredPreparation.checked
  dsimp only
  cases (seekCode H (global_large I b) width e m ptr 0).value <;> rfl

end Ohlc.StoredNodes

