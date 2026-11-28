import StoredPreparation.Ready

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def seek {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (root : Word q) (x : Vertex)
    (range : ∀i,(lookupStored H large n root x).value=some i → i<2^q) : BitWork (Word q) :=
  let result:=lookupStored H large n root x
  ⟨lookupWord result range,result.bitOperations+8*fee q⟩

theorem seek_exact (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (x : Vertex) (mem : x∈Bridge.vertices I) :
    (seek H (global_large I b) (getIndices H (global_large I b) header).value.count.val
      (getIndices H (global_large I b) header).value.vertices x (lookup_range I b H header ready x)).value.val=
      (lookupBits I b (Bridge.vertices I) x mem).value.val := by
  have sp:=header_specs I b H header ready
  have eq : (lookupStored H (global_large I b) (getIndices H (global_large I b) header).value.count.val
      (getIndices H (global_large I b) header).value.vertices x).value=
      some (lookupBits I b (Bridge.vertices I) x mem).value.val := by
    rw [sp.1]
    exact lookup_stored_bits I b H (global_large I b) (Bridge.vertices I) _ sp.2.2 x mem
  exact lookup_word_exact _ (lookup_range I b H header ready x) _ eq

structure Compiled (q : Nat) where
  packet : Packet q
  next : Word q
  count : Word q

def emptyPacket (q : Nat) : Packet q:=⟨zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q⟩

/-- Actual stored checker and stored endpoint searches. All certificates are
    propositions. No typed Cache, vertex list or Code is a runtime parameter. -/
def compilePacket (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    BitWork (Compiled (globalWidth I b)) :=
  let p:=getIndices H (global_large I b) header
  let e:=checked I b H header ptr c pad ready.1
  if yes : e.value.1.allowed=true then
    let s:=seek H (global_large I b) p.value.count.val p.value.vertices e.value.1.origin
      (lookup_range I b H header ready.1 e.value.1.origin)
    let t:=seek H (global_large I b) p.value.count.val p.value.vertices e.value.1.destination
      (lookup_range I b H header ready.1 e.value.1.destination)
    let signed:=signBits (q:=globalWidth I b) neg e.value.1.gain
    let wire:=encodeIntegerBits (by have h:=global_large I b; omega) signed.value
      (checked_signed_fits I b fit H header ptr c pad neg ready)
    let opcode : Word (globalWidth I b):=⟨if e.value.1.units==0 then 1 else 2,by split <;> have h:=global_large I b <;> omega⟩
    ⟨⟨⟨opcode,s.value,t.value,wire.value.tag,wire.value.payload,zeroWord _⟩,e.value.2,p.value.count⟩,
      p.bitOperations+e.bitOperations+s.bitOperations+t.bitOperations+signed.bitOperations+wire.bitOperations+48*fee (globalWidth I b)⟩
  else
    ⟨⟨emptyPacket _,e.value.2,p.value.count⟩,p.bitOperations+e.bitOperations+48*fee (globalWidth I b)⟩

theorem compile_count (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    (compilePacket I b fit H header ptr c pad neg ready).value.count.val=(Bridge.vertices I).length := by
  unfold compilePacket
  dsimp only
  split <;> exact (header_specs I b H header ready.1).1

theorem compile_next (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    (compilePacket I b fit H header ptr c pad neg ready).value.next=(readCodeNode H (global_large I b) ptr).value.2 := by
  unfold compilePacket
  dsimp only
  split <;> rfl

attribute [local irreducible] checked EagerBit.evaluateBits GraphBit.lookupBits seek getIndices

theorem compile_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (e : Code) (es : List Code) (codes : CodesRep H (global_large I b) ptr (e::es))
    (fields : CodeFields I e)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    (compilePacket I b fit H header ptr c pad neg ready).value.packet=
      (transferPacketBits (global_large I b) dim
        (Arena.compileBits I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields).value).value := by
  have value:=(checked_value I b H header ptr c pad ready.1 e es codes).1
  by_cases allowed : (checked I b H header ptr c pad ready.1).value.1.allowed=true
  · have ea : (EagerBit.evaluateBits I (buildCache I).value c pad e).value.allowed=true:=by rw [←value];exact allowed
    have mem:=checked_endpoints I b H header ptr c pad ready allowed
    have s:=seek_exact I b H header ready.1 _ mem.1
    have t:=seek_exact I b H header ready.1 _ mem.2
    have cap : (Bridge.vertices I).length<2^(globalWidth I b) := by
      have cap:=(getIndices H (global_large I b) header).value.count.isLt
      rw [(header_specs I b H header ready.1).1] at cap
      exact cap
    let sn:=lookupBits I b (Bridge.vertices I) _ mem.1
    let tn:=lookupBits I b (Bridge.vertices I) _ mem.2
    have sw : (seek H (global_large I b) (getIndices H (global_large I b) header).value.count.val
        (getIndices H (global_large I b) header).value.vertices
        (checked I b H header ptr c pad ready.1).value.1.origin
        (lookup_range I b H header ready.1 _)).value=
        (⟨sn.value.val,Nat.lt_trans sn.value.isLt cap⟩ : Word (globalWidth I b)):=Fin.ext s
    have tw : (seek H (global_large I b) (getIndices H (global_large I b) header).value.count.val
        (getIndices H (global_large I b) header).value.vertices
        (checked I b H header ptr c pad ready.1).value.1.destination
        (lookup_range I b H header ready.1 _)).value=
        (⟨tn.value.val,Nat.lt_trans tn.value.isLt cap⟩ : Word (globalWidth I b)):=Fin.ext t
    unfold compilePacket Arena.compileBits
    dsimp only
    simp only [allowed,ea,dif_pos,transferPacketBits,encodeTransfer,signBits,encodeIntegerBits]
    rw [sw,tw]
    dsimp only [sn,tn]
    simp only [value]
    by_cases zero : (EagerBit.evaluateBits I (buildCache I).value c pad e).value.units==0
    · simp only [zero,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq,if_true,if_false]
    · simp only [zero,Bool.not_true,Bool.not_false,Bool.false_eq_true,Bool.true_eq,if_true,if_false]
  · have ea : ¬(EagerBit.evaluateBits I (buildCache I).value c pad e).value.allowed=true:=by rw [←value];exact allowed
    unfold compilePacket Arena.compileBits
    dsimp only
    simp only [allowed,ea,Bool.false_eq_true,dite_false,transferPacketBits,encodeTransfer,emptyPacket]

end StoredPreparation
end Ohlc
