import Gate5.Dispatch
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery

def queryCall (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b+1)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) (i : Fin 10) :
    BitWork (Option (Wire (w+2))) :=
  let out := readStored I b fit i x H d
  let eq : globalWidth I b+3=w+2 := by omega
  let mem := cast (congrArg Heap eq) out.heap
  let ref := cast (congrArg Word eq) out.value
  let rz := capture (q:=w+2) (eq ▸ widthPlusThreeLarge I b) mem ref
  ⟨rz.value,out.bitOperations+rz.bitOperations⟩

def specSlot (I : Instance) (b : Nat) (fit : InputFits I b)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (i : Fin 10) : Option Weight :=
  if queryCheck I (widened_large (global_large I b)) i
      (img.queries[i.val]'(by rw [len];exact i.isLt)) (scoreAt I b fit i)
  then some (scoreAt I b fit i) else none

attribute [local irreducible] PostShape.readStored checkedView guardedParse prefixManifest

theorem query_call_handoff (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) (w : Nat) (same : w=globalWidth I b+1)
    (v : View (globalWidth I b+1)) (ok : (checkedView I b x).value=some v)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) (i : Fin 10) :
    SlotResult (queryCall I b fit w same x H d) i=specSlot I b fit img len i ∧
    (queryCall I b fit w same x H d i).bitOperations≤2000000000000000000*(scale I b x)^9 ∧
    (readStored I b fit i x H d).heap.allocatedWords=5 := by
  subst w
  obtain ⟨d',H',img',q,trust,len',man',parsed',found,header,ending,_,here⟩ :=
    stored_input_exact I b x v ok i
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (man.symm.trans man'))
  have ei := Option.some.inj (parsed.symm.trans parsed')
  subst img'
  let a := img.queries[i.val]'(by rw [len];exact i.isLt)
  have record : q=⟨a.hdr,q.base,advance q.base a.hdr⟩ := by
    cases q with
    | mk h start stop =>
      change h=a.hdr at header
      change stop=advance start a.hdr at ending
      rw [header,ending]
  obtain ⟨_,val,_,_,words,cost,_,_⟩ := installed_single_query_root I b fit i x H d trust q.base a here
    (found.trans (congrArg some record))
  let out := readStored I b fit i x H d
  have read := capture_exact (widthPlusThreeLarge I b) out.heap out.value
  dsimp only [SlotResult,queryCall]
  change (capture (widthPlusThreeLarge I b) out.heap out.value).value.map decodeWire=_ ∧
    out.bitOperations+(capture (widthPlusThreeLarge I b) out.heap out.value).bitOperations≤_ ∧ _
  rw [read.1,read.2]
  have eq : N I+(globalWidth I b+1)+x.words.size+2=scale I b x := by unfold scale;omega
  rw [eq] at cost
  exact ⟨val,cost,words⟩

theorem parsed_handoff (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (ok : (checkedView I b x).value=some v) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1)),
      (prefixManifest I b x).value=some (d,H) ∧
      (guardedParse x).value=some img ∧ DirectoryRep d v ∧
      v.output=img.output ∧ img.queries.length=10 ∧
      BoundaryOK x ∧ d.heap.allocatedWords=168 ∧ H.allocatedWords=40 ∧ H.next=11 := by
  obtain ⟨d,img,H,manifest,_,words,hist,next,len,reads⟩ :=
    prefix_query_readout I b x v ok
  obtain ⟨d',img',H',man',_,_,parsed,_,_⟩ := (prefix_manifest_exact I b x).1 v ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (manifest.symm.trans man'))
  obtain ⟨safe,ten,_,imp,pGuard,form,_,_⟩ := checked_view_representation I b x v ok
  have equals : imp=img' := Option.some.inj (pGuard.symm.trans parsed)
  subst imp
  obtain ⟨_,d'',dirEq,representation⟩ := (prefix_records_exact I b x).2 v ok
  have owner : d''=d := by
    have somePrefix : (prefixRecords I b x).value=some d := by
      unfold prefixManifest at man'
      dsimp only at man'
      split at man'
      · contradiction
      · rename_i chosen same
        cases z : (loadAtWidth I b ((configuration I b).value+1)
          (congrArg (·+1) (configuration_value I b)) x chosen).value with
        | none => simp only [z,Option.map_none] at man'; contradiction
        | some kept =>
          simp only [z,Option.map_some] at man'
          have eq := (Prod.mk.inj (Option.some.inj man')).1
          rw [←eq]
          exact same
    exact Option.some.inj (dirEq.symm.trans somePrefix)
  subst d''
  have length' := frame_length (guarded_parse_good x img' parsed).2.2
  rw [List.length_finRange] at length'
  exact ⟨d,H,img',manifest,parsed,representation,by rw [form];rfl,length',safe,words,hist,next⟩

end Ohlc.Gate5
