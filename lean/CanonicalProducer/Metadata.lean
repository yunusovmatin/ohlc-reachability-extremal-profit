import CanonicalProducer.Prepare
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CanonicalProducer
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation SingleQuery
open StoredPreparation MatrixStore RankedStore PowerStore ChargedGraph

def metadataObserved (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (w : Nat) (same : w=globalWidth I b) : BitWork (Meta (globalWidth I b)) :=
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := prepareObservedGraph I b fit c true neg w same
  let p := cast (congrArg (fun q=>Action q (Word q)) same.symm) prep
  let result := @loadMetadataAt w p (same.symm ▸ global_large I b) (same.symm ▸ record_space I b)
  cast (congrArg (fun q=>BitWork (Meta q)) same) result

theorem metadata_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (w : Nat) (same : w=globalWidth I b) :
    metadataObserved I b fit id w same=CompleteVerifier.metadata I b fit id := by
  subst w
  unfold metadataObserved loadMetadataAt CompleteVerifier.metadata
  dsimp only
  simp only [prepare_observed_graph_exact]
  rfl

/-- The execution boundary between instance-only preparation and the verifier
    callbacks. The two bounded header comparisons use the prepared metadata. -/
structure PreparedShape (q : Nat) where
  metadata : BitWork (Meta q)
  passes : Bool
  prefixCharge : Nat

def prepareForShape (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (h : QueryHeader (globalWidth I b+1)) (w : Nat) (same : w=globalWidth I b) :
    PreparedShape (globalWidth I b) :=
  let m := metadataObserved I b fit id w same
  ⟨m,shapeGate h m.value,m.bitOperations+128*fee (parserWidth (w+1))⟩

/-- This variant is actually called by the stored query entry. Its metadata
    path runs the cached consumer. Its node and score callbacks are inherited. -/
def headerObserved (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b) : BitWork (Option Weight) :=
  let F := fee (parserWidth (w+1))
  let prepared := prepareForShape I b fit id h w same
  let m := prepared.metadata
  if gate : prepared.passes=true then
    let dim := (of_decide_eq_true gate).1.trans (by
      change (metadataObserved I b fit id w same).value.count.val=_
      rw [metadata_observed_exact]
      exact (metadata_values I b fit id).1)
    finish F m.bitOperations (configuredHeaderNodes I b fit id x base h dim backed space)
      (fun _=>scoreWork I b fit id)
      (rootAt x base h backed space (widened_large (global_large I b)) m.value)
  else ⟨none,prepared.prefixCharge⟩

attribute [local irreducible] metadataObserved CompleteVerifier.metadata configuredHeaderNodes finish scoreWork rootAt

theorem header_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (base : Nat) (h : QueryHeader (globalWidth I b+1))
    (backed : advance base h≤x.words.size) (space : 22*headerCount h+2<2^(globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b) :
    headerObserved I b fit id x base h backed space w same=evaluateHeader I b fit id x base h backed space := by
  subst w
  let old := CompleteVerifier.metadata I b fit id
  let new := metadataObserved I b fit id (globalWidth I b) rfl
  have eq : new=old := metadata_observed_exact I b fit id _ rfl
  by_cases pass : shapeGate h old.value=true
  · have fresh : shapeGate h new.value=true := by rw [eq]; exact pass
    unfold headerObserved prepareForShape evaluateHeader
    exact (dif_pos fresh).trans (by rw [dif_pos pass]; simp only [metadata_observed_exact])
  · have fresh : ¬shapeGate h new.value=true := by rw [eq]; exact pass
    unfold headerObserved prepareForShape evaluateHeader
    exact (dif_neg fresh).trans (by rw [dif_neg pass]; simp only [metadata_observed_exact])

end Ohlc.CanonicalProducer

