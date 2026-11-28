import ParserRepair.ViewBoundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def loadShared {w : Nat} (wide : Nat) (same : wide=w) (x : External w)
    (hs : List (QueryHeader w)) : BitWork (Option (List (QueryImage w))) :=
  let raw := @loadViews wide (cast (congrArg External same.symm) x)
    (cast (congrArg (fun n=>List (QueryHeader n)) same.symm) hs) 16
  ⟨cast (congrArg (fun n=>Option (List (QueryImage n))) same) raw.value,raw.bitOperations⟩

theorem load_shared_exact {w : Nat} (wide : Nat) (same : wide=w) (x : External w)
    (hs : List (QueryHeader w)) : loadShared wide same x hs=loadViews x hs 16 := by
  subst wide
  rfl

theorem view_existing {I : Instance} {b : Nat} (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) :
    (viewWithWidth I b x w same).value=(guardedParse x).value.map viewOf := by
  rw [view_with_width_exact]
  have p := prefix_value I b x
  rw [prefix_eq] at p
  dsimp only at p
  exact (view_guard_refines (widened_large (global_large I b)) x).1.trans
    (congrArg (Option.map viewOf) p)

theorem view_present {I : Instance} {b : Nat} (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) (v : View (globalWidth I b+1))
    (pass : (viewWithWidth I b x w same).value=some v) :
    ∃ img, (guardedParse x).value=some img ∧ v=viewOf img := by
  rw [view_existing] at pass
  cases old : (guardedParse x).value with
  | none => rw [old] at pass; cases pass
  | some img =>
    rw [old] at pass
    exact ⟨img,rfl,(Option.some.inj pass).symm⟩

theorem view_loaded {I : Instance} {b : Nat} (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) (v : View (globalWidth I b+1))
    (pass : (viewWithWidth I b x w same).value=some v) (as : List (QueryImage (globalWidth I b+1)))
    (loaded : (loadShared w same x v.headers).value=some as) :
    BoundaryOK x ∧ Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) as := by
  obtain ⟨img,parsed,rfl⟩ := view_present x w same v pass
  have good := guarded_parse_good x img parsed
  rw [load_shared_exact] at loaded
  have s : (loadViews x (img.queries.map (·.hdr)) 16).value=some as := loaded
  rw [load_views_exact good.2.2] at s
  have sameAs := Option.some.inj s
  subst as
  exact ⟨good.1,good.2.2⟩

/-- Selected verifier. The parser validates a bounded view of the physical
    payload before the legacy continuation records are materialised. -/
def runFromView (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : BitWork Bool :=
  let cfg := configuration I b
  let w := cfg.value+1
  let same := congrArg (·+1) (configuration_value I b)
  let view := viewWithWidth I b x w same
  let fixed := cfg.bitOperations+view.bitOperations+384*fee (parserWidth w)
  match h : view.value with
  | none => ⟨false,fixed⟩
  | some v =>
    let a := loadShared w same x v.headers
    match loaded : a.value with
    | none => ⟨false,fixed+a.bitOperations⟩
    | some as =>
      let f := view_loaded x w same v h as loaded
      let qs := dispatchShared I b fit x f.1 w same 16 (List.finRange 10) as f.2
      match qs.value with
      | none => ⟨false,fixed+a.bitOperations+qs.bitOperations⟩
      | some scores =>
        let out := outputShared w same (widened_large (global_large I b)) scores v.output
        ⟨out.value,fixed+a.bitOperations+qs.bitOperations+out.bitOperations⟩

theorem view_verifier_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : (runFromView I b fit x).value=guarded fit x := by
  rw [←guarded_parsed_exact fit x]
  unfold runFromView guardedParsed
  dsimp only
  split
  · rename_i h
    rw [view_existing] at h
    cases old : (guardedParse x).value with
    | none => rfl
    | some img => rw [old] at h; cases h
  · rename_i v pass
    obtain ⟨img,old,rfl⟩ := view_present x _ _ v pass
    have good := guarded_parse_good x img old
    have eq : (loadShared ((configuration I b).value+1) (congrArg (·+1) (configuration_value I b))
        x (viewOf img).headers).value=some img.queries := by
      rw [load_shared_exact]
      exact load_views_exact good.2.2
    split
    · rename_i bad
      rw [eq] at bad
      cases bad
    · rename_i as success
      rw [eq] at success
      cases success
      simp only [old,dispatch_shared_exact,CompleteVerifier.queries_work_value]
      cases h : gatherScores I b fit (List.finRange 10) img.queries <;>
        simp only [h,output_shared_exact,output_work_value,viewOf]

theorem view_verifier_rejects_bad_extent (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : ¬BoundaryOK x) :
    (runFromView I b fit x).value=false ∧
    (configuration I b).bitOperations≤(runFromView I b fit x).bitOperations := by
  unfold runFromView
  dsimp only
  split
  · exact ⟨rfl,by dsimp only; omega⟩
  · rename_i v pass
    rw [view_existing,(guarded_parse_rejected_charge x bad).1] at pass
    cases pass

theorem view_verifier_emitted (I : Instance) (b : Nat) (fit : InputFits I b) :
    (runFromView I b fit (emittedInput I b fit)).value=true :=
  (view_verifier_exact I b fit _).trans (guarded_emitted_acceptance I b fit)

end Ohlc.ParserRepair


