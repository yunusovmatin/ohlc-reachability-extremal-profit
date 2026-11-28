import Ohlc.StoredEagerAuditRoot
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

/-- Public stored-only interface. Even the formal signature has no typed Cache
    or Code data input; represented Cache existence is an erased proposition. -/
def run (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache ptr : Word q)
    (c : Component) (pad : Bool) (valid : ∃C : Cache I,CacheRep I H large cache C) : Action q (EdgeData × Word q) :=
  let node:=readCodeNode H large ptr
  let context:=readContext H large cache
  let rep : ContextRep I H large context.value:=by
    obtain ⟨C,cacheRep⟩:=valid
    exact read_context_rep I H large cache C cacheRep
  let edge:=evaluateBits I H large context.value rep c pad node.value.1
  ⟨(edge.value,node.value.2),H,node.bitOperations+context.bitOperations+edge.bitOperations+32*fee q⟩

theorem run_check (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache ptr : Word q)
    (c : Component) (pad : Bool) (C : Cache I) (rep : CacheRep I H large cache C) :
    run I H large cache ptr c pad ⟨C,rep⟩=check I H large cache C rep ptr c pad := rfl

theorem arena_checker_root (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache ptr : Word (globalWidth I b)) (c : Component) (pad : Bool) (C : Cache I)
    (cacheRep : CacheRep I H (global_large I b) cache C) (e : Code) (es : List Code)
    (codes : CodesRep H (global_large I b) ptr (e::es)) (generated : e∈CandidateArena.reference I c) :
    (run I H (global_large I b) cache ptr c pad ⟨C,cacheRep⟩).value.1=(EagerBit.evaluateBits I C c pad e).value ∧
    (run I H (global_large I b) cache ptr c pad ⟨C,cacheRep⟩).heap=H ∧
    CodesRep H (global_large I b) (run I H (global_large I b) cache ptr c pad ⟨C,cacheRep⟩).value.2 es ∧
    (run I H (global_large I b) cache ptr c pad ⟨C,cacheRep⟩).bitOperations≤32000000000000*(N I+1)*(combinedWidth I b)^2 ∧
    (∀s∈integerCatalogue I C e,∀x∈s,intWidth x≤globalWidth I b) ∧
    (∀i∈naturalCatalogue I C e,natWidth i≤globalWidth I b) := by
  rw [run_check]
  exact stored_eager_checker_verified I b fit H cache C cacheRep ptr c pad e es codes generated

theorem arena_arbitrary_code_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (cache ptr : Word q)
    (c : Component) (pad : Bool) (C : Cache I) (cacheRep : CacheRep I H large cache C)
    (e : Code) (es : List Code) (codes : CodesRep H large ptr (e::es)) :
    (run I H large cache ptr c pad ⟨C,cacheRep⟩).value.1=(EagerBit.evaluateBits I C c pad e).value ∧
    CodesRep H large (run I H large cache ptr c pad ⟨C,cacheRep⟩).value.2 es ∧
    (run I H large cache ptr c pad ⟨C,cacheRep⟩).heap=H := by
  rw [run_check]; exact arbitrary_code_value I H large cache C cacheRep ptr c pad e es codes

end StoredEager
end Ohlc
