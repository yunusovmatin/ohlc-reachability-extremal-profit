import CanonicalProducer.Operations
set_option autoImplicit false
namespace Ohlc.CanonicalProducer
open Weighted Storage Bit Arena Tropical Continuation SingleQuery StoredNodes GuardedVerifier
open CompleteVerifier RecordStore ChargedGraph WitnessCertificate

theorem shape_preparation_independent_of_header (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (x y : QueryHeader (globalWidth I b+1)) (w : Nat) (width : w=globalWidth I b) :
    (prepareForShape I b fit id x w width).metadata=(prepareForShape I b fit id y w width).metadata ∧
    (prepareForShape I b fit id x w width).prefixCharge=(prepareForShape I b fit id y w width).prefixCharge :=
  ⟨rfl,rfl⟩

theorem shape_handoff_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (a : QueryImage (globalWidth I b+1))
    (facts : HeaderOK (widened_large (global_large I b)) id a.hdr ∧ a.cells.length=headerCount a.hdr)
    (w : Nat) (width : w=globalWidth I b) :
    (prepareForShape I b fit id a.hdr w width).passes=true ↔
      QueryShape I (widened_large (global_large I b)) id a := by
  change shapeGate a.hdr (metadataObserved I b fit id w width).value=true ↔ _
  rw [metadata_observed_exact]
  exact shape_gate_exact I b fit id a facts

theorem missing_query_skips_preparation (I : Instance) (b : Nat) (fit : InputFits I b)
    (id : Fin 10) (x : External (globalWidth I b+1))
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (width : w=globalWidth I b)
    (miss : (readQueryCached I b H d cap ce id w width).value=none) :
    evaluateObserved I b fit id x H d cap ce F w width =
      ⟨none,(readQueryCached I b H d cap ce id w width).bitOperations+64*F⟩ := by
  unfold evaluateObserved
  dsimp only
  rw [miss]

end Ohlc.CanonicalProducer
