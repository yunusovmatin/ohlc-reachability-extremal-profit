import ChargedGraph.SourceAudit
set_option autoImplicit false
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes CompleteVerifier Continuation GuardedVerifier WitnessCertificate

theorem metadata_shape_rejection (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b)
    (fail : shapeGate h (metadataCached I b fit i w same).value≠true) :
    headerCached I b fit i x base h backed space w same =
      ⟨none,(metadataCached I b fit i w same).bitOperations+128*fee (parserWidth (w+1))⟩ := by
  unfold headerCached
  exact dif_neg fail

/-- The stored handle and both address and historical heap bounds are
    independent of the certificate and its shape guard. -/
theorem prepared_cached_storage (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let out := prepareCached I b fit c pad neg w same
    out.value.val<out.heap.next ∧ out.heap.next≤6300*(N I+1)^3 ∧ out.heap.next<2^w ∧
      out.heap.allocatedWords≤171000*(N I+1)^5 ∧
      out.heap.allocatedWords*w≤13680000*(N I+1)^5*combinedWidth I b := by
  subst w
  dsimp only
  rw [prepare_cached_exact]
  obtain ⟨_,live,addr,fits,history,bits,_,_⟩ := complete_preparation_root I b fit c pad neg
  exact ⟨live,addr,fits,history,bits⟩

end Ohlc.ChargedGraph

