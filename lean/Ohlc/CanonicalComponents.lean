import Ohlc.CanonicalCosts
set_option autoImplicit false
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def terminalSlot : Terminal → Fin 4 | .live=>1 | .nonloss=>2 | .loss=>3

theorem wanted_terminal (t : Terminal) : wanted (terminalSlot t)=.terminal t := by cases t <;> rfl

theorem shared_component_indices (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    let r:=executeCanonical I b fit
    let j:=terminalSlot c.terminal
    (inspectVertices r.heap (global_large I b) r.value.2.count.val r.value.2.vertices).value=
      (GraphBit.indexedVertices I b (buildCache I).value).value ∧
    (storedIndex r.value.2 0).val=(Bridge.locate (Bridge.vertices I) sourceVertex (sourceMem I)).val ∧
    (storedIndex r.value.2 j).val=
      (GraphBit.lookupBits I b (Bridge.vertices I) (.terminal c.terminal) (terminalMem I c.terminal)).value.val := by
  dsimp only
  refine ⟨canonical_indexed_exact I b fit,canonical_index_exact I b fit 0,?_⟩
  have x:=(canonical_indices_root I b fit (terminalSlot c.terminal)).2.2.2
  simpa only [wanted_terminal] using x

theorem ABAC_last_order :
    Bridge.unique ([.boundary 0 .waiting,.boundary 1 .waiting,.boundary 0 .waiting,.terminal .live] : List Vertex)=
      [.boundary 1 .waiting,.boundary 0 .waiting,.terminal .live] := by decide

theorem signed_peaks_are_distinct :
    (equalVertex 32 (.boundary 1 (.active (-9))) (.boundary 1 (.active 9))).value=false := by decide

theorem terminal_tags_are_distinct :
    (equalVertex 32 (.terminal .live) (.terminal .nonloss)).value=false ∧
    (equalVertex 32 (.terminal .nonloss) (.terminal .loss)).value=false := by decide

end CanonicalArena
end Ohlc
