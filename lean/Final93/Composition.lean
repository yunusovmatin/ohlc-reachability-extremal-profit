import Final93.Installed
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Final93
open Storage Bit Arena Tropical Weighted Total WitnessCertificate WitnessFinish Witness GuardedVerifier StoredNodes CompleteVerifier Gate5 RecordStore Continuation

def VerifierFacts (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : Prop :=
    (Gate5.run I b fit x).value=guarded fit x ∧
    (Gate5.run I b fit x).bitOperations≤22000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 ∧
    ContinuationOK I b fit x ∧
    ((prefixRecords I b x).historyWords≤356+240*x.words.size ∧
      (prefixRecords I b x).historyWords<2^parserWidth (globalWidth I b+1) ∧
      (prefixRecords I b x).historyWords*fee (parserWidth (globalWidth I b+1))≤
        (prefixRecords I b x).bitOperations ∧ (prefixRecords I b x).committed≤10 ∧
      (prefixRecords I b x).bitOperations≤51000000000*(N I+(globalWidth I b+1)+x.words.size+2)^3) ∧
    (¬BoundaryOK x → (Gate5.run I b fit x).value=false ∧
      (prefixManifest I b x).value=none ∧ (prefixRecords I b x).historyWords=0 ∧
      (prefixRecords I b x).committed=0 ∧ 2*I.rest.length≤(Gate5.run I b fit x).bitOperations) ∧
    ((guardedParse x).value=none → (prefixManifest I b x).value=none ∧ (Gate5.run I b fit x).value=false) ∧
    ((Gate5.run I b fit x).value=true →
      ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
        img.queries.length=10 ∧
        (∀ k : Fin 10, ∀ hk : k.val<img.queries.length,
          independentlyCheck I b fit k img.queries[k.val]=true ∧ VerifiedRoot I b fit k img.queries[k.val]) ∧
        checkOutput (widened_large (global_large I b))
          (fun id=>componentRaw I (TenStore.componentAt id) (TenStore.signAt id)) img.output=true ∧
        TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value ∧
        ∀ g : Goal, (resultId g img.output).val=(resultId g (actualImage I b fit).output).val) ∧
    (Gate5.run I b fit (emittedInput I b fit)).value=true ∧
    ((Gate5.run I b fit x).value=true → GaplessFrom I.first.O I.bars →
      ∀ (g : Goal) (img : CertificateImage (globalWidth I b+1)),
        parsePacked (widened_large (global_large I b)) x.words.toList=some img →
        ∀ profit : Int, parseWeight (widened_large (global_large I b)) (resultWire g img.output)=some (.finite profit) →
          ∃ i : Fin 10, ∃ h : i.val<img.queries.length, ∃ r : RootClaim (Bridge.vertices I).length,
          let a := img.queries[i.val]
          let c := TenStore.componentAt i
          (resultId g img.output).val=i.val ∧ i∈g.ids ∧
          parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
            a.hdr.stages.val a.hdr.terminal=some (some r) ∧
          ∃ es completed, ∃ e : DetailedExecution I,
            Accepted I c (stripPadding es) completed profit ∧
            budget I.params c=completed+paddingCount es ∧
            schedulePeaks I.params Ohlc.initial e.ticks=walkPeaks es ∧
            e.terminal.control.completed=completed ∧ terminalControl c.terminal completed e.terminal.control ∧
            objective I.params c e.finalPrice e.terminal=profit)

theorem verifier_facts (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : VerifierFacts I b fit x :=
  Gate5.complete_stored_guarded_root I b fit x

theorem scales_agree (I : Instance) (b : Nat) :
    (N I+1)^6≤64*(N I)^6 ∧
    budgetFactor I b=(N I+1)^6*ceilLog2 (I.params.K+1)*
      (b+ceilLog2 (I.params.K+1)+ceilLog2 (N I+1))^2 := by
  have nonempty : 0<N I := by change 0<(I.first::I.rest).length; simp
  have h := Nat.pow_le_pow_left (show N I+1≤2*N I by omega) 6
  rw [Nat.mul_pow] at h
  exact ⟨h,rfl⟩

/-- The completed clauses. Producer bit-operation fields remain recorded
    counters. The audit identifies the separate operational premise that
    is still required before promoting this to the complete theorem. -/
theorem composed_values_and_recorded_bounds (I : Instance) (b : Nat) (fit : InputFits I b) :
    NumericalFacts I b fit ∧ ConstructionFacts I b fit ∧ WireFacts I b fit ∧ ReplayFacts I b fit ∧
    (∀ x : External (globalWidth I b+1), VerifierFacts I b fit x) ∧
    ((N I+1)^6≤64*(N I)^6 ∧
      budgetFactor I b=(N I+1)^6*ceilLog2 (I.params.K+1)*
        (b+ceilLog2 (I.params.K+1)+ceilLog2 (N I+1))^2) :=
  ⟨numerical_facts I b fit,construction_facts I b fit,wire_facts I b fit,
    replay_facts I b fit,verifier_facts I b fit,scales_agree I b⟩

end Ohlc.Final93
