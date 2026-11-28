import Gate5.History
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery WitnessFinish
attribute [local irreducible] prefixManifest checkedView guardedParse dispatchQueries

/-- Successful parser handoff for the actual width and owners selected by run,
    with all chronological allocations charged, including a failing call. -/
def ContinuationOK (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : Prop :=
  let w := (configuration I b).value+1
  let eq := congrArg (·+1) (configuration_value I b)
  ∀ d H, (prefixManifest I b x).value=some (d,H) →
    let qs := (dispatchQueries I b fit w eq x H d).value
    BoundaryOK x ∧ d.heap.allocatedWords=168 ∧ H.allocatedWords=40 ∧ H.next=11 ∧
    (∀ i : Fin 166,d.ptr.val<d.heap.next ∧ 2≤i.val+2 ∧ i.val+2<d.heap.allocatedWords ∧
      i.val+2<2^parserWidth (globalWidth I b+1)) ∧
    ∃ (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
      (room : qs.visits≤10) (hist : Fin 10 → Nat),
      (guardedParse x).value=some img ∧
      qs.written≤10 ∧ qs.scores.heap.allocatedWords=22 ∧
      (qs.accepted=true → qs.visits=10 ∧ qs.written=10) ∧
      (qs.accepted=false → qs.written<10 ∧ qs.visits=qs.written+1 ∧
        ∀ i : Fin 10, i.val=qs.written → specSlot I b fit img len i=none) ∧
      (∀ i : Fin 10, i.val<qs.written →
        specSlot I b fit img len i=some (loadScore qs.scores i).value ∧
        wordWidth (loadScore qs.scores i).value≤globalWidth I b+3) ∧
      (∀ i, let result := readStored I b fit i x H d
        let a := img.queries[i.val]'(by rw [len];exact i.isLt)
        ∃ (base : Nat) (trust : BoundaryOK x)
          (here : ParsedHere (widened_large (global_large I b)) i x base a),
          hist i=queryArenaHistory I b fit i x base a.hdr (physically_backed here)
            (pool_space x trust base _ (physically_backed here)) ∧
          result.value.val<result.heap.next ∧ result.heap.next<2^(globalWidth I b+3) ∧
          result.heap.allocatedWords=5) ∧
      (∀ i : Fin 20, qs.scores.ptr.val<qs.scores.heap.next ∧
        2≤i.val+2 ∧ i.val+2<qs.scores.heap.allocatedWords ∧ i.val+2<2^(w+2)) ∧
      (prefixRecords I b x).historyWords+H.allocatedWords+qs.scores.heap.allocatedWords+
        ((Visited qs.visits room).map hist).sum≤
        356+240*x.words.size+62+qs.visits*(1000000*(scale I b x)^7)

theorem guarded_ownership (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : ContinuationOK I b fit x := by
  unfold ContinuationOK
  dsimp only
  intro d H dir
  cases cv : (checkedView I b x).value with
  | none =>
    rw [(prefix_manifest_exact I b x).2 cv] at dir
    contradiction
  | some v =>
    obtain ⟨d',H',img,man,parsed,rep,_,len,safe,dWords,hWords,next⟩ := parsed_handoff I b x v cv
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (dir.symm.trans man))
    let w := (configuration I b).value+1
    let eq := congrArg (·+1) (configuration_value I b)
    obtain ⟨written,_,_,scoreWords,yes,no,fields,_⟩ :=
      stored_dispatch I b fit x v cv img len w eq H d dir parsed
    obtain ⟨room,hist,source,score,paid⟩ :=
      stored_query_ownership I b fit x v cv img len w eq H d dir parsed
    refine ⟨safe,dWords,hWords,next,?_,img,len,room,hist,parsed,written,scoreWords,
      fun h=>(yes h).1 |> fun a=>⟨a,(yes h).2.1⟩,no,?_,source,score,paid⟩
    · intro i
      obtain ⟨live,lower,upper,width⟩ := raw_address d i
      rw [d.extent] at upper
      rw [dWords]
      exact ⟨live,lower,upper,width⟩
    · intro i h
      have stored := fields i h
      have correct := (specSlot_some I b fit img len i _ stored).2
      refine ⟨stored,?_⟩
      rw [correct]
      exact PowerStore.actual_scalar_width I b fit (TenStore.componentAt i) (TenStore.signAt i)

/-- Includes committed and discarded parser storage on every input array. -/
theorem all_parser_history (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    r.historyWords≤356+240*x.words.size ∧
    r.historyWords<2^parserWidth (globalWidth I b+1) ∧
    r.historyWords*fee (parserWidth (globalWidth I b+1))≤r.bitOperations ∧
    r.committed≤10 ∧
    r.bitOperations≤51000000000*(N I+(globalWidth I b+1)+x.words.size+2)^3 := by
  obtain ⟨_,cost,words,capacity,charged,committed,_⟩ := complete_record_prefix I b x
  exact ⟨words,capacity,charged,committed,cost⟩

theorem guarded_no_manifest (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (noneParsed : (guardedParse x).value=none) :
    (prefixManifest I b x).value=none ∧ (run I b fit x).value=false := by
  have view : (checkedView I b x).value=none := by
    rw [(checked_view_refines I b x).1,noneParsed]
    rfl
  have man := (prefix_manifest_exact I b x).2 view
  exact ⟨man,by simp only [run,man]⟩

theorem guarded_rejected_descriptor (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : ¬BoundaryOK x) :
    (run I b fit x).value=false ∧ (prefixManifest I b x).value=none ∧
    (prefixRecords I b x).historyWords=0 ∧ (prefixRecords I b x).committed=0 ∧
    2*I.rest.length≤(run I b fit x).bitOperations := by
  obtain ⟨pn,pw,pc,paid⟩ := (complete_record_prefix I b x).2.2.2.2.2.2.1 bad
  have g := guarded_no_manifest I b fit x (guarded_parse_rejected_charge x bad).1
  refine ⟨g.2,g.1,pw,pc,?_⟩
  unfold run
  simp only [g.1]
  have raw : (prefixRecords I b x).bitOperations≤(prefixManifest I b x).bitOperations := by
    unfold prefixManifest
    simp only [pn]
    omega
  omega

def VerifiedRoot (I : Instance) (b : Nat) (fit : InputFits I b)
    (i : Fin 10) (a : QueryImage (globalWidth I b+1)) : Prop :=
  let n := (Bridge.vertices I).length
  let c := TenStore.componentAt i
  let large := widened_large (global_large I b)
  QueryShape I large i a ∧
    ((parseRoot large n a.hdr.stages.val a.hdr.terminal=some none ∧ scoreAt I b fit i=.infinity) ∨
     ∃ r, parseRoot large n a.hdr.stages.val a.hdr.terminal=some (some r) ∧
       scoreAt I b fit i=.finite r.root.gain ∧
       Bridge.Reach I c true (TenStore.signAt i)
         (Bridge.decode I (Bridge.sourceIndex I)) (Bridge.decode I (Bridge.terminalIndex I c))
         (budget I.params c) r.root.gain)

/-- Validity of every accepted root, independent of gaplessness. -/
theorem checked_root_values (I : Instance) (b : Nat) (fit : InputFits I b)
    (i : Fin 10) (a : QueryImage (globalWidth I b+1)) (pass : independentlyCheck I b fit i a=true) :
    VerifiedRoot I b fit i a :=
  query_check_sound I (widened_large (global_large I b)) i a (scoreAt I b fit i) pass

/-- The original physical-attainment contract, transferred over the actual
    stored verifier. A gapless price series is a premise of attainment. -/
theorem accepted_attaining_execution (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : (run I b fit x).value=true)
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
  accepted_physical I b fit x ((guarded_value I b fit x).trans ((guarded_exact I b fit x).symm.trans pass))
    gap g img parsed profit reported

theorem complete_stored_guarded_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (run I b fit x).value=guarded fit x ∧
    (run I b fit x).bitOperations≤22000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 ∧
    ContinuationOK I b fit x ∧
    ((prefixRecords I b x).historyWords≤356+240*x.words.size ∧
      (prefixRecords I b x).historyWords<2^parserWidth (globalWidth I b+1) ∧
      (prefixRecords I b x).historyWords*fee (parserWidth (globalWidth I b+1))≤
        (prefixRecords I b x).bitOperations ∧ (prefixRecords I b x).committed≤10 ∧
      (prefixRecords I b x).bitOperations≤51000000000*(N I+(globalWidth I b+1)+x.words.size+2)^3) ∧
    (¬BoundaryOK x → (run I b fit x).value=false ∧
      (prefixManifest I b x).value=none ∧ (prefixRecords I b x).historyWords=0 ∧
      (prefixRecords I b x).committed=0 ∧ 2*I.rest.length≤(run I b fit x).bitOperations) ∧
    ((guardedParse x).value=none → (prefixManifest I b x).value=none ∧ (run I b fit x).value=false) ∧
    ((run I b fit x).value=true →
      ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
        img.queries.length=10 ∧
        (∀ k : Fin 10, ∀ hk : k.val<img.queries.length,
          independentlyCheck I b fit k img.queries[k.val]=true ∧ VerifiedRoot I b fit k img.queries[k.val]) ∧
        checkOutput (widened_large (global_large I b))
          (fun id=>componentRaw I (TenStore.componentAt id) (TenStore.signAt id)) img.output=true ∧
        TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value ∧
        ∀ g : Goal, (resultId g img.output).val=(resultId g (actualImage I b fit).output).val) ∧
    (run I b fit (emittedInput I b fit)).value=true ∧
    ((run I b fit x).value=true → GaplessFrom I.first.O I.bars →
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
            objective I.params c e.finalPrice e.terminal=profit) := by
  have value := guarded_exact I b fit x
  refine ⟨value,guarded_cost I b fit x,guarded_ownership I b fit x,all_parser_history I b x,
    guarded_rejected_descriptor I b fit x,guarded_no_manifest I b fit x,?_,
    (guarded_exact I b fit _).trans (guarded_emitted_acceptance I b fit),
    accepted_attaining_execution I b fit x⟩
  intro ok
  have old := (guarded_value I b fit x).trans (value.symm.trans ok)
  obtain ⟨img,h,ten,all,checks⟩ := accepted_queries I b fit x old
  obtain ⟨other,h',out,ids⟩ := accepted_report I b fit x old
  have same := Option.some.inj (h.symm.trans h')
  subst other
  exact ⟨img,h,ten,fun i hi=>⟨all i hi,checked_root_values I b fit i _ (all i hi)⟩,checks,out,ids⟩

end Ohlc.Gate5

