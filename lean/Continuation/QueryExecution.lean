import Continuation.NodeInput
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000
namespace Ohlc.Continuation
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore
attribute [local irreducible] Bridge.vertices metadata scoreWork nodeAtHeader atConfiguration configuration rootAt

/-- The old per-query sequence on a fixed-size header and a bounded slice.
    This interface exposes which inherited routines still need a runtime audit. -/
def queryAtHeader (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1)) :
    BitWork (Option Weight) :=
  let large := widened_large (global_large I b)
  let F := fee (parserWidth (globalWidth I b+1))
  let m := metadata I b fit id
  if gate : shapeGate h m.value=true then
    let dim : h.dimension.val=(Bridge.vertices I).length := by
      have facts := (metadata_values I b fit id).1
      unfold shapeGate at gate
      exact (of_decide_eq_true gate).1.trans facts
    let config := configuration I b
    let answer := nodeAtHeader I b fit id x base h dim backed space config.value (configuration_value I b)
    let charged := answer.bitOperations+config.bitOperations
    if answer.value.accepted then
      let score := scoreWork I b fit id
      let root := rootAt x base h backed space large m.value score.value
      ⟨if root.value then some score.value else none,
        m.bitOperations+charged+score.bitOperations+root.bitOperations+128*F⟩
    else ⟨none,m.bitOperations+charged+128*F⟩
  else ⟨none,m.bitOperations+128*F⟩

end Ohlc.Continuation

