import SingleQuery.Branches
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation

attribute [local irreducible] globalWidth parserWidth prefixRecords prefixManifest loadBacked Continuation.readQuery queryOffsets

theorem parsed_manifest_position {w : Nat} {x : External w} {H : Heap (parserWidth w)}
    {large : 12<2^w} {base seg : Nat} {ids : List (Fin 10)} {images : List (QueryImage w)}
    (frame : Frame large x.words.toList base ids images) (stored : Backed x H seg base images)
    (j : Fin images.length) :
    let id := ids[j.val]'(by rw [←frame_length frame]; exact j.isLt)
    ∃ p s, p.val=seg+j.val ∧ SliceAt H p s (advance s images[j.val].hdr) ∧
      ParsedHere large id x s images[j.val] := by
  induction frame generalizing seg with
  | done => exact Fin.elim0 j
  | step base id ids img images rest parsed tail ih =>
    cases stored with
    | step => 
      rename_i ptr addrEq segment lenCells extent words later
      have actualSlice : SliceAt H ptr base (advance base img.hdr) := by assumption
      cases j using Fin.cases with
      | zero => exact ⟨ptr,base,by simpa only [Nat.add_zero] using addrEq,actualSlice,rest,parsed⟩
      | succ j =>
        obtain ⟨p,s,addr,rep,here⟩ := ih later j
        exact ⟨p,s,by simp only [Fin.val_succ];omega,rep,here⟩

theorem stored_input_exact (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (q : QueryRef (globalWidth I b+1)) (trust : BoundaryOK x) (len : img.queries.length=10),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      (prefixManifest I b x).value=some (d,H) ∧
      (guardedParse x).value=some img ∧
      (readQuery (w:=globalWidth I b+1) H d (2^(globalWidth I b+1)) rfl i).value=some q ∧
      q.header=a.hdr ∧ q.ending=advance q.base a.hdr ∧
      HeaderOK (widened_large (global_large I b)) i q.header ∧
      ParsedHere (widened_large (global_large I b)) i x q.base a := by
  obtain ⟨d,img,H,manifest,alloc,next,parsed,old,backed⟩ := (prefix_manifest_exact I b x).1 v ok
  have facts := guarded_parse_good x img parsed
  have len := frame_length facts.2.2
  rw [List.length_finRange] at len
  let j : Fin img.queries.length := ⟨i.val,by rw [len];exact i.isLt⟩
  obtain ⟨p,s,addr,cell,here⟩ := parsed_manifest_position facts.2.2 backed j
  have id : (List.finRange 10)[j.val]'(by rw [List.length_finRange];exact i.isLt)=i := by
    apply Fin.ext
    rw [List.getElem_finRange]
    rfl
  have hp : ParsedHere (widened_large (global_large I b)) i x s img.queries[j.val] := by
    simpa only [id] using here
  obtain ⟨_,d',dir,rep⟩ := (prefix_records_exact I b x).2 v ok
  obtain ⟨safe,ten,_,other,otherParsed,view,_,_⟩ := checked_view_representation I b x v ok
  have sameImg := Option.some.inj (parsed.symm.trans otherParsed)
  subst other
  obtain ⟨old',count,hist,H',kept,next',back'⟩ :=
    load_backed_exact x d' v rep facts.1 (widened_large (global_large I b)) img.queries (by rw [view];rfl) facts.2.2
  have otherManifest : (prefixManifest I b x).value=some (d',H') := by
    simp only [prefixManifest,dir,load_at_width_exact,kept,Option.map_some]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (manifest.symm.trans otherManifest))
  obtain ⟨s',read,_,_,_⟩ := read_query_exact x H d _ rfl v rep img.queries (by rw [view];rfl) backed len i
  have ptr : (⟨i.val+1,small_address _ _ (by have bound:=i.isLt;omega)⟩ : Word (parserWidth (globalWidth I b+1)))=p :=
    Fin.ext (by change i.val+1=p.val;change p.val=1+i.val at addr;omega)
  have off : (queryOffsets (w:=globalWidth I b+1) H i).value=(s,advance s img.queries[j.val].hdr) := by
    unfold queryOffsets
    dsimp only
    rw [ptr]
    exact (read_slice_exact H p _ _ cell).1
  have qpos : s'=s := by
    have hdr := read_query_header d (2^(globalWidth I b+1)) rfl v rep ten i
    have actual := read
    simp only [Continuation.readQuery,hdr,off] at actual
    exact congrArg QueryRef.base (Option.some.inj actual) |>.symm
  subst s'
  obtain ⟨rest,parsedQuery⟩ := hp
  exact ⟨d,H,img,_,safe,len,manifest,parsed,read,rfl,rfl,
    (query_header_facts _ i _ rest _ parsedQuery).1,rest,parsedQuery⟩

end Ohlc.SingleQuery






