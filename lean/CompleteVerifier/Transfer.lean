import CompleteVerifier.Guarantees
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Tropical WitnessFinish WitnessVerifier

theorem preserved_truncation :
    ∃ (ws : List (Word flatWidth)) (room : ws.length+3<2^flatWidth),
      let large := widened_large (global_large flatInstance 4)
      let alloc := materialise large ws (show ws.length+2<2^flatWidth by omega)
      let forged := extendedDescriptor large ws room
      verifyBuffer flatInstance 4 flat_fits alloc.heap alloc.value=false ∧
      verifyBuffer flatInstance 4 flat_fits alloc.heap forged=true ∧
      (runGuarded flatInstance 4 flat_fits ⟨ws.toArray,forged⟩).value=false := by
  obtain ⟨ws,room,truth,forge,guard⟩ := guarded_preserved_truncation
  exact ⟨ws,room,truth,forge,(guarded_value flatInstance 4 flat_fits _).trans guard⟩

theorem accepted_physical (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : (runGuarded I b fit x).value=true)
    (gap : GaplessFrom I.first.O I.bars)
    (g : Goal) (img : CertificateImage (globalWidth I b+1))
    (parsed : parsePacked (widened_large (global_large I b)) x.words.toList=some img)
    (profit : Int) (reported : parseWeight (widened_large (global_large I b)) (resultWire g img.output)=some (.finite profit)) :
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
        objective I.params c e.finalPrice e.terminal=profit :=
  guarded_physical_attainment I b fit x ((guarded_value I b fit x).symm.trans pass) gap g img parsed profit reported

theorem rejects_forged_gain (I : Instance) (b : Nat) (fit : InputFits I b)
    (x y : External (globalWidth I b+1)) (id : Fin 10)
    (pass : (runGuarded I b fit x).value=true)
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
    (runGuarded I b fit y).value=false :=
  (guarded_value I b fit y).trans
    (guarded_preserves_forged_gain_rejection I b fit x y id
      ((guarded_value I b fit x).symm.trans pass) corrupt)

end Ohlc.CompleteVerifier

