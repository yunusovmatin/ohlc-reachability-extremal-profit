import GuardedVerifier.Transfer
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.GuardedVerifier
open Storage Bit Arena Weighted Tropical WitnessCertificate WitnessFinish WitnessVerifier

theorem guarded_physical_attainment (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : guarded fit x=true)
    (gap : GaplessFrom I.first.O I.bars)
    (g : Goal) (img : CertificateImage (globalWidth I b+1))
    (parsed : parsePacked (widened_large (global_large I b)) x.words.toList=some img)
    (profit : Int) (reported : parseWeight (widened_large (global_large I b)) (resultWire g img.output)=some (.finite profit)) :
    ∃ i : Fin 10, ∃ h : i.val<img.queries.length, ∃ r : WitnessCertificate.RootClaim (Bridge.vertices I).length,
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
        objective I.params c e.finalPrice e.terminal=profit := by
  rw [parse_packed_exact] at parsed
  exact verified_goal_attains I b fit _ (guarded_accept_implies_bitstream fit x pass) gap g img parsed profit reported

theorem guarded_preserved_truncation :
    ∃ (ws : List (Word flatWidth)) (room : ws.length+3<2^flatWidth),
      let large := widened_large (global_large flatInstance 4)
      let a := materialise large ws (show ws.length+2<2^flatWidth by omega)
      let forged := extendedDescriptor large ws room
      verifyBuffer flatInstance 4 flat_fits a.heap a.value=false ∧
      verifyBuffer flatInstance 4 flat_fits a.heap forged=true ∧
      guarded flat_fits ⟨ws.toArray,forged⟩=false := by
  obtain ⟨ws,room,_,_,oldTruth,oldForge⟩ := physical_truncation_changes_acceptance
  exact ⟨ws,room,oldTruth,oldForge,guarded_truncation flat_fits ws room⟩

end Ohlc.GuardedVerifier

