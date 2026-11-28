import ParserRepair.Continue
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier
attribute [local irreducible] configuration prefixAt parseConfigured guardedParse

theorem repaired_rejects_bad_extent (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : ¬BoundaryOK x) :
    (run I b fit x).value=false ∧
    (configuration I b).bitOperations≤(run I b fit x).bitOperations := by
  have no := prefix_at_bad (widened_large (global_large I b)) x bad
  unfold run
  dsimp only
  split
  · rw [at_existing_width,no]
    exact ⟨rfl,by dsimp only; omega⟩
  · rename_i a accepted
    rw [at_existing_width,no] at accepted
    cases accepted

theorem repaired_accepts_emission (I : Instance) (b : Nat) (fit : InputFits I b) :
    (run I b fit (emittedInput I b fit)).value=true :=
  (repaired_value I b fit _).trans (guarded_emitted_acceptance I b fit)

theorem repaired_transfers_guarantees (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : (run I b fit x).value=(runGuarded I b fit x).value :=
  (repaired_value I b fit x).trans (guarded_value I b fit x).symm

theorem parser_counter_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (parseConfigured I b x).value=(guardedParse x).value ∧
    (parseConfigured I b x).bitOperations≤50000000000*(N I+1+(globalWidth I b+1)+x.words.size+1)^3 ∧
    (¬BoundaryOK x → (run I b fit x).value=false ∧
      2*I.rest.length≤(run I b fit x).bitOperations) ∧
    (∀ img, (parseConfigured I b x).value=some img →
      BoundaryOK x ∧ Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries) ∧
    (run I b fit x).value=guarded fit x := by
  refine ⟨prefix_value I b x,prefix_polynomial I b x,?_,?_,repaired_value I b fit x⟩
  · intro bad
    obtain ⟨value,cost⟩ := repaired_rejects_bad_extent I b fit x bad
    exact ⟨value,Nat.le_trans (width_traversal_charged I b) cost⟩
  · intro img ok
    obtain ⟨bnd,_,frame⟩ := prefix_frames I b x img ok
    exact ⟨bnd,frame⟩

end Ohlc.ParserRepair

