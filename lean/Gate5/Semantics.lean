import Gate5.Entry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery
attribute [local irreducible] queryCall dispatchQueries prefixManifest checkedView guardedParse gatherScores readReport

theorem after_manifest_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (w : Nat) (same : w=globalWidth I b+1)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) (rep : DirectoryRep d v)
    (out : v.output=img.output) :
    (afterManifest I b fit w same x H d).value=
      match gatherScores I b fit (List.finRange 10) img.queries with
      | none => false
      | some scores => checkOutput (widened_large (global_large I b)) (getScore scores) img.output := by
  subst w
  let qs := dispatchQueries I b fit (globalWidth I b+1) rfl x H d
  have info := stored_dispatch I b fit x v ok img len (globalWidth I b+1) rfl H d man parsed
  obtain ⟨_,_,_,_,yes,no,_,_⟩ := info
  change (qs.value.accepted=true → _) at yes
  change (qs.value.accepted=false → _) at no
  unfold afterManifest finishQueries
  dsimp only
  change (if qs.value.accepted then _ else _ : BitWork Bool).value=_
  cases pass : qs.value.accepted with
  | true =>
    have found := (yes pass).2.2
    have correct (i : Fin 10) : (loadScore qs.value.scores i).value=scoreAt I b fit i :=
      (specSlot_some I b fit img len i _ (found i)).2
    have all (i : Fin 10) : queryCheck I (widened_large (global_large I b)) i
        (img.queries[i.val]'(by rw [len];exact i.isLt)) (scoreAt I b fit i)=true :=
      (specSlot_some I b fit img len i _ (found i)).1
    have g := gather_if fit (List.finRange 10) img.queries (by rw [len,List.length_finRange])
      (by
        intro j hj _
        have fin : j<10 := by simpa only [List.length_finRange] using hj
        simpa only [List.getElem_finRange] using all ⟨j,fin⟩)
    rw [g,if_pos (by simpa only [pass])]
    change (readReport (widened_large (global_large I b)) d qs.value.scores).value=_
    rw [read_report_exact _ d qs.value.scores v rep,out]
    have lhs : (fun i=>(loadScore qs.value.scores i).value)=scoreAt I b fit := funext correct
    change _=checkOutput (widened_large (global_large I b)) (getScore ((List.finRange 10).map (scoreAt I b fit))) img.output
    rw [lhs,funext (protocol_slot_score I b fit)]
  | false =>
    obtain ⟨stop,_,bad⟩ := no pass
    let i : Fin 10 := ⟨qs.value.written,stop⟩
    have dead := bad i rfl
    have fail : gatherScores I b fit (List.finRange 10) img.queries=none := by
      cases e : gatherScores I b fit (List.finRange 10) img.queries with
      | none => rfl
      | some scores =>
        have s := gather_scores_exact I b fit _ _ scores e
        have p := s.2.2 i.val (by simpa using i.isLt) (by rw [len];exact i.isLt)
        have check : queryCheck I (widened_large (global_large I b)) i
            (img.queries[i.val]'(by rw [len];exact i.isLt)) (scoreAt I b fit i)=true := by
          simpa only [List.getElem_finRange] using p
        unfold specSlot at dead
        simp only [check,if_true] at dead
        contradiction
    simp only [fail,pass,Bool.false_eq_true,if_false]

theorem guarded_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : (run I b fit x).value=guarded fit x := by
  rw [←guarded_parsed_exact fit x]
  cases check : (checkedView I b x).value with
  | none =>
    have p₁ := (prefix_manifest_exact I b x).2 check
    have p₂ : (guardedParse x).value=none := by
      cases g : (guardedParse x).value with
      | none => rfl
      | some img =>
        have e := (checked_view_refines I b x).1
        rw [check,g] at e
        simp at e
    simp only [run,p₁,guardedParsed,p₂]
  | some v =>
    obtain ⟨d,H,img,man,parsed,rep,out,len,_,_,_,_⟩ := parsed_handoff I b x v check
    simp only [run,man,guardedParsed,parsed]
    exact after_manifest_exact I b fit x v check img len ((configuration I b).value+1)
      (congrArg (·+1) (configuration_value I b)) H d man parsed rep out

end Ohlc.Gate5
