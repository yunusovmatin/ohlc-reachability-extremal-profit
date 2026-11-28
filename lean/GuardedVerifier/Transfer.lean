import GuardedVerifier.Boundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate WitnessFinish
attribute [local irreducible] emit construct actualImage

theorem materialise_segment_one {w : Nat} (large : 12<2^w) (ws : List (Word w))
    (room : ws.length+2<2^w) : (materialise large ws room).value.segment.val=1 := by
  unfold materialise
  dsimp only
  rw [allocate_id]
  rfl

theorem emitted_segment_one (I : Instance) (b : Nat) (fit : InputFits I b) :
    (emit I b fit).buffer.value.segment.val=1 := by
  rw [emit.eq_def]
  dsimp only
  rw [materialise_count_value]
  exact materialise_segment_one _ _ _

/-- Trusted readout for the emitter only. The external verification path
    receives an array and never calls the unguarded heap reader. -/
def emittedInput (I : Instance) (b : Nat) (fit : InputFits I b) :
    External (globalWidth I b+1) :=
  let a := (emit I b fit).buffer
  ⟨((readBuffer a.heap a.value).value.getD []).toArray,a.value⟩

theorem emitted_input_words (I : Instance) (b : Nat) (fit : InputFits I b) :
    (emittedInput I b fit).words.toList=certificateWords (actualImage I b fit) := by
  unfold emittedInput
  dsimp only
  rw [read_buffer_exact _ _ _ (emit_buffer I b fit).1]
  simp

theorem emitted_input_boundary (I : Instance) (b : Nat) (fit : InputFits I b) :
    BoundaryOK (emittedInput I b fit) := by
  let x := emittedInput I b fit
  let words := certificateWords (actualImage I b fit)
  have rep := (emit_buffer I b fit).1
  have count : x.words.size=words.length := by
    have same := congrArg List.length (emitted_input_words I b fit)
    simpa only [Array.length_toList] using same
  change (emit I b fit).buffer.value.segment.val=1 ∧
    (emit I b fit).buffer.value.length.val=x.words.size ∧
    (emit I b fit).buffer.value.length.val+2<2^(globalWidth I b+1)
  exact ⟨emitted_segment_one I b fit,rep.length.trans count.symm,by rw [rep.length]; exact rep.extent⟩

theorem emitted_input_rep (I : Instance) (b : Nat) (fit : InputFits I b) :
    BufferRep (emit I b fit).buffer.heap (emittedInput I b fit).claim
      (emittedInput I b fit).words.toList := by
  rw [emitted_input_words]
  exact (emit_buffer I b fit).1

theorem guarded_emitted_acceptance (I : Instance) (b : Nat) (fit : InputFits I b) :
    guarded fit (emittedInput I b fit)=true := by
  rw [guarded_matches_backed fit _ _ (emitted_input_boundary I b fit) (emitted_input_rep I b fit)]
  exact emitted_certificate_accepted I b fit

theorem guarded_preserves_report (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : guarded fit x=true) :
    ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
      TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value ∧
      ∀ g : Goal, (resultId g img.output).val=(resultId g (actualImage I b fit).output).val := by
  rw [parse_packed_exact]
  exact verified_report_is_a3 I b fit _ (guarded_accept_implies_bitstream fit x pass)

theorem guarded_preserves_forged_gain_rejection (I : Instance) (b : Nat) (fit : InputFits I b)
    (x y : External (globalWidth I b+1)) (id : Fin 10)
    (pass : guarded fit x=true)
    (corrupt : ∀ image altered,
      parse (widened_large (global_large I b)) (wordStream x.words.toList)=some image →
      parse (widened_large (global_large I b)) (wordStream y.words.toList)=some altered →
      ∀ h₁ : id.val<image.queries.length, ∀ h₂ : id.val<altered.queries.length,
        let a := image.queries[id.val]
        let f := altered.queries[id.val]
        ∃ r : RootClaim (Bridge.vertices I).length,
          parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
            a.hdr.stages.val a.hdr.terminal=some (some r) ∧
          parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
            f.hdr.stages.val f.hdr.terminal=some (some {r with root:={r.root with gain:=r.root.gain+1}})) :
    guarded fit y=false := by
  cases yPass : guarded fit y
  · rfl
  · have bad := verify_rejects_tampered_query I b fit _ _ id
      (guarded_accept_implies_bitstream fit x pass) corrupt
    rw [guarded_accept_implies_bitstream fit y yPass] at bad
    cases bad

end Ohlc.GuardedVerifier

