import WitnessCertificate.Accept
import WitnessCertificate.OutputSound
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical WitnessFinish
attribute [local irreducible] construct readOutput

def verifyBuffer (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b+1)) (buf : Buffer (globalWidth I b+1)) : Bool :=
  match (readBuffer H buf).value with
  | none => false
  | some ws => verify I b fit (wordStream ws)

theorem emitted_certificate_accepted (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := emit I b fit
    verifyBuffer I b fit out.buffer.heap out.buffer.value=true := by
  dsimp only
  unfold verifyBuffer
  rw [read_buffer_exact _ _ _ (emit_buffer I b fit).1]
  exact constructed_certificate_accepted I b fit

theorem output_group_checks {w : Nat} (large : 12<2^w) (raw : Fin 10 → Weight) (p : OutputPacket w)
    (pass : checkOutput large raw p=true) :
    (∀ g : Goal, groupCheck large raw g.ids (resultId g p) (resultWire g p)=true) ∧
      p.results.empty.val=(if (select raw quotaLow).isNone then 1 else 0) := by
  unfold checkOutput at pass
  simp only [Bool.and_eq_true,decide_eq_true_eq] at pass
  refine ⟨?_,pass.2⟩
  intro g
  cases g
  · exact pass.1.1.1.1
  · exact pass.1.1.1.2
  · exact pass.1.1.2
  · exact pass.1.2

theorem compared_outputs_equal {w : Nat} (large : 12<2^w) (raw : Fin 10 → Weight)
    (a b : OutputPacket w) (pa : checkOutput large raw a=true) (pb : checkOutput large raw b=true) :
    (∀ g : Goal, (resultId g a).val=(resultId g b).val) ∧
      TenStore.packetValue a.results=TenStore.packetValue b.results := by
  obtain ⟨ga,ea⟩ := output_group_checks large raw a pa
  obtain ⟨gb,eb⟩ := output_group_checks large raw b pb
  have eq (g : Goal) : (resultId g a).val=(resultId g b).val ∧
      decodeWire (resultWire g a)=decodeWire (resultWire g b) := by
    have aa := group_check_spec large raw g.ids _ _ (ga g)
    have bb := group_check_spec large raw g.ids _ _ (gb g)
    cases h : select raw g.ids with
    | none =>
      rw [h] at aa bb
      exact ⟨aa.1.trans bb.1.symm,(parse_weight_value large _ _ aa.2).trans
        (parse_weight_value large _ _ bb.2).symm⟩
    | some p =>
      rcases p with ⟨k,z⟩
      rw [h] at aa bb
      exact ⟨aa.1.trans bb.1.symm,(parse_weight_value large _ _ aa.2).trans
        (parse_weight_value large _ _ bb.2).symm⟩
  refine ⟨(fun g => (eq g).1),?_⟩
  have ml := (eq .markedLo).2
  have mh := (eq .markedHi).2
  have ql := (eq .quotaLo).2
  have qh := (eq .quotaHi).2
  change decodeWire a.results.markedLo=decodeWire b.results.markedLo at ml
  change decodeWire a.results.markedHi=decodeWire b.results.markedHi at mh
  change decodeWire a.results.quotaLo=decodeWire b.results.quotaLo at ql
  change decodeWire a.results.quotaHi=decodeWire b.results.quotaHi at qh
  unfold TenStore.packetValue
  rw [ml,mh,ql,qh,ea.trans eb.symm]

theorem verified_report_is_a3 (I : Instance) (b : Nat) (fit : InputFits I b) (bs : List Bool)
    (ok : verify I b fit bs=true) :
    ∃ img, parse (widened_large (global_large I b)) bs=some img ∧
      TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value ∧
      ∀ g : Goal, (resultId g img.output).val=(resultId g (actualImage I b fit).output).val := by
  obtain ⟨img,parsed,_,_,reported⟩ := verify_checked I b fit bs ok
  obtain ⟨ids,results⟩ := compared_outputs_equal _ _ _ _ reported (actual_output_accepted I b fit)
  have source := (read_output_exact (global_large I b) (TenStore.directorySpace I b) _ _
    (construct_rep I b fit)).2.1
  change TenStore.packetValue (actualImage I b fit).output.results=(construct I b fit).value at source
  exact ⟨img,parsed,results.trans (source.trans (construct_value I b fit)),ids⟩

theorem verified_goal_attains (I : Instance) (b : Nat) (fit : InputFits I b) (bs : List Bool)
    (pass : verify I b fit bs=true) (gap : GaplessFrom I.first.O I.bars)
    (g : Goal) (img : CertificateImage (globalWidth I b+1))
    (parsed : parse (widened_large (global_large I b)) bs=some img)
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
        objective I.params c e.finalPrice e.terminal=profit := by
  let large := widened_large (global_large I b)
  let raw := fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id)
  obtain ⟨actual,decode,len,each,allGroups⟩ := verify_checked I b fit bs pass
  have eq : actual=img := Option.some.inj (decode.symm.trans parsed)
  subst actual
  have group := group_check_spec large raw g.ids _ _ ((output_group_checks large raw img.output allGroups).1 g)
  cases e : select raw g.ids with
  | none =>
    rw [e] at group
    have bad := reported.symm.trans group.2
    cases bad
  | some win =>
    rcases win with ⟨i,z⟩
    rw [e] at group
    obtain ⟨mem,score⟩ := select_member raw g.ids i z e
    have p := Weight.finite.inj (Option.some.inj (reported.symm.trans group.2))
    have h : i.val<img.queries.length := by rw [len]; exact i.isLt
    let a := img.queries[i.val]
    have own := each i h
    have rvalue := independent_score I b fit i
    have cost : (scoreAt I b fit i)=.finite z := rvalue.trans score
    rcases (query_check_sound I large i a (scoreAt I b fit i) own).2 with absent | ⟨r,present,rawGain,_⟩
    · have bad := cost.symm.trans absent.2
      cases bad
    · have gain : z=r.root.gain := Weight.finite.inj (cost.symm.trans rawGain)
      obtain ⟨_,physical⟩ := checked_query_physical I b fit i a own gap r present
      refine ⟨i,h,r,group.1,mem,present,?_⟩
      rw [p,gain]
      exact physical

theorem emitted_verified_report (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := emit I b fit
    verifyBuffer I b fit out.buffer.heap out.buffer.value=true ∧
    TenStore.packetValue (actualImage I b fit).output.results=(TenStore.evaluate I b fit).value ∧
    (actualBits I b fit).length≤
      121500*((Bridge.vertices I).length+1)^2*(Total.ceilLog2 (I.params.K+1)+1)*combinedWidth I b ∧
    out.bitOperations≤2100000000000000000*budgetFactor I b := by
  have emitOK := emitted_certificate_accepted I b fit
  have pass := constructed_certificate_accepted I b fit
  obtain ⟨img,parsed,report,_⟩ := verified_report_is_a3 I b fit (actualBits I b fit) pass
  rw [actual_roundtrip] at parsed
  have eq := Option.some.inj parsed
  subst img
  exact ⟨emitOK,report,certificate_size I b fit,serialization_total I b fit⟩

end Ohlc.WitnessCertificate

