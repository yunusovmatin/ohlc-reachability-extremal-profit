import OperationalBridge

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def HeaderReady (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b)) : Prop :=
  ∃p : IndexPacket (globalWidth I b),IndexNode H (global_large I b) header p ∧
    p.count.val=(Bridge.vertices I).length ∧
    CacheRep I H (global_large I b) p.cache (buildCache I).value ∧
    VerticesRep H (global_large I b) p.vertices (Bridge.vertices I)

def Ready (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (c : Component) : Prop :=
  HeaderReady I b H header ∧
    ∃e es,CodesRep H (global_large I b) ptr (e::es) ∧ e∈CandidateArena.reference I c

theorem header_specs (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header) :
    let p:=(getIndices H (global_large I b) header).value
    p.count.val=(Bridge.vertices I).length ∧
    CacheRep I H (global_large I b) p.cache (buildCache I).value ∧
    VerticesRep H (global_large I b) p.vertices (Bridge.vertices I) := by
  obtain ⟨p,pr,count,cache,vs⟩:=ready
  rw [get_indices_value H (global_large I b) header p pr]
  exact ⟨count,cache,vs⟩

def checked (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (c : Component) (pad : Bool)
    (ready : HeaderReady I b H header) : Action (globalWidth I b) (EdgeData × Word (globalWidth I b)) :=
  let p:=getIndices H (global_large I b) header
  let run:=StoredEager.run I H (global_large I b) p.value.cache ptr c pad
    ⟨(buildCache I).value,(header_specs I b H header ready).2.1⟩
  ⟨run.value,H,p.bitOperations+run.bitOperations+8*fee (globalWidth I b)⟩

theorem checked_value (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (c : Component) (pad : Bool)
    (ready : HeaderReady I b H header) (e : Code) (es : List Code)
    (codes : CodesRep H (global_large I b) ptr (e::es)) :
    (checked I b H header ptr c pad ready).value.1=
      (EagerBit.evaluateBits I (buildCache I).value c pad e).value ∧
    (checked I b H header ptr c pad ready).value.2=(readCodeNode H (global_large I b) ptr).value.2 ∧
    CodesRep H (global_large I b) (checked I b H header ptr c pad ready).value.2 es := by
  have result:=StoredEager.arena_arbitrary_code_value I H (global_large I b)
    (getIndices H (global_large I b) header).value.cache ptr c pad (buildCache I).value
    (header_specs I b H header ready).2.1 e es codes
  exact ⟨result.1,rfl,result.2.1⟩

theorem lookup_range (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header : Word (globalWidth I b)) (ready : HeaderReady I b H header)
    (x : Vertex) (i : Nat)
    (hit : (lookupStored H (global_large I b) (getIndices H (global_large I b) header).value.count.val
      (getIndices H (global_large I b) header).value.vertices x).value=some i) : i<2^(globalWidth I b) := by
  have sp:=header_specs I b H header ready
  rw [sp.1] at hit
  have range:=lookup_stored_range H (global_large I b) (Bridge.vertices I)
    (getIndices H (global_large I b) header).value.vertices sp.2.2 x i hit
  have cap:=(getIndices H (global_large I b) header).value.count.isLt
  rw [sp.1] at cap
  omega

theorem checked_endpoints (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (header ptr : Word (globalWidth I b)) (c : Component) (pad : Bool)
    (ready : Ready I b H header ptr c)
    (allowed : (checked I b H header ptr c pad ready.1).value.1.allowed=true) :
    (checked I b H header ptr c pad ready.1).value.1.origin∈Bridge.vertices I ∧
    (checked I b H header ptr c pad ready.1).value.1.destination∈Bridge.vertices I := by
  obtain ⟨e,es,codes,generated⟩:=ready.2
  have value:=(checked_value I b H header ptr c pad ready.1 e es codes).1
  rw [value] at allowed ⊢
  have legal:=(evaluate_bits_legal I (buildCache I).value c pad e).mp allowed
  rw [evaluate_bits_value,(edge_fields I (buildCache I).value c pad e).1,
    (edge_fields I (buildCache I).value c pad e).2.1]
  exact ⟨(Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal),
    (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal)⟩

theorem checked_signed_fits (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    Fits (globalWidth I b) (.finite (Bridge.sign neg (checked I b H header ptr c pad ready.1).value.1.gain)) := by
  obtain ⟨e,es,codes,generated⟩:=ready.2
  rw [(checked_value I b H header ptr c pad ready.1 e es codes).1]
  have fields:=measured_candidate_fields I (buildCache I).value c e (by
    rw [←candidates_bits_value,←CandidateArena.reference_bits I (buildCache I).value c];exact generated)
  exact generated_signed_fits I b fit (buildCache I).value c pad neg e fields

theorem checked_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad : Bool) (ready : Ready I b H header ptr c) :
    (checked I b H header ptr c pad ready.1).bitOperations≤
      32000000000000*(N I+1)*(combinedWidth I b)^2+32*fee (globalWidth I b) := by
  obtain ⟨e,es,codes,generated⟩:=ready.2
  have root:=StoredEager.arena_checker_root I b fit H
    (getIndices H (global_large I b) header).value.cache ptr c pad (buildCache I).value
    (header_specs I b H header ready.1).2.1 e es codes generated
  change (getIndices H (global_large I b) header).bitOperations+_+8*fee (globalWidth I b)≤_
  rw [get_indices_cost]
  have bound:=root.2.2.2.1
  simp only [Nat.add_mul] at *
  omega

end StoredPreparation
end Ohlc
