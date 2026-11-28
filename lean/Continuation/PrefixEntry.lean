import Continuation.QueryExecution
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- Width is measured explicitly at the handoff. The casts are proof-only. -/
def loadAtWidth (I : Instance) (b : Nat) (w : Nat) (same : w=globalWidth I b+1)
    (x : External (globalWidth I b+1)) (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    BitWork (Option (Heap (parserWidth (globalWidth I b+1)))) :=
  let v := loadBacked (w:=w) (cast (congrArg External same.symm) x)
    (cast (congrArg (fun k=>Bank (parserWidth k) 166) same.symm) d)
  ⟨cast (congrArg (fun k=>Option (Heap (parserWidth k))) same) v.retained,v.bitOperations⟩

theorem load_at_width_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b+1)
    (x : External (globalWidth I b+1)) (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    (loadAtWidth I b w same x d).value=(loadBacked x d).retained := by
  subst w
  rfl

/-- Return references to the original directory and the new slice manifest. -/
def prefixManifest (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    BitWork (Option (Bank (parserWidth (globalWidth I b+1)) 166 × Heap (parserWidth (globalWidth I b+1)))) :=
  let p := prefixRecords I b x
  let config := configuration I b
  let w := config.value+1
  let fixed := p.bitOperations+config.bitOperations+16*fee (parserWidth w)
  match p.value with
  | none => ⟨none,fixed⟩
  | some d =>
    let v := loadAtWidth I b w (congrArg (·+1) (configuration_value I b)) x d
    ⟨v.value.map (fun H=>(d,H)),fixed+v.bitOperations⟩

theorem prefix_manifest_exact (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (∀ v,(checkedView I b x).value=some v →
      ∃ d img H,(prefixManifest I b x).value=some (d,H) ∧
        d.heap.allocatedWords=168 ∧ H.next=11 ∧
        (guardedParse x).value=some img ∧ (loadViews x v.headers 16).value=some img.queries ∧
        Backed x H 1 16 img.queries) ∧
    ((checkedView I b x).value=none → (prefixManifest I b x).value=none) := by
  constructor
  · intro v pass
    obtain ⟨d,img,H,prior,allocated,parsed,old,kept,count,words,next,rep,cost⟩ := retained_manifest I b x v pass
    refine ⟨d,img,H,?_,allocated,next,parsed,old,rep⟩
    simp only [prefixManifest,prior,load_at_width_exact,kept,Option.map_some]
  · intro fail
    have r := (rejected_has_no_reference I b x fail).1
    simp only [prefixManifest,r]

theorem load_at_width_cost (I : Instance) (b w : Nat) (same : w=globalWidth I b+1)
    (x : External (globalWidth I b+1)) (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    (loadAtWidth I b w same x d).bitOperations≤(16*w+4700)*fee (parserWidth w) := by
  subst w
  exact (load_backed_cost x d).2.2

theorem prefix_manifest_cost (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let w := globalWidth I b+1
    (prefixManifest I b x).bitOperations≤
      51000000000*(N I+w+x.words.size+2)^3+
      (2*(N I+1)+8*w+48)*fee w+
      (16*w+4716)*fee (parserWidth w) := by
  dsimp only
  have front := (complete_record_prefix I b x).2.1
  have setup := configuration_cost I b
  unfold prefixManifest
  dsimp only
  split
  · rw [configuration_value]
    simp only [Nat.add_mul] at setup ⊢
    omega
  · rename_i d live
    have adapt := load_at_width_cost I b ((configuration I b).value+1)
      (congrArg (·+1) (configuration_value I b)) x d
    have scalar : fee (parserWidth ((configuration I b).value+1)) =
        fee (parserWidth (globalWidth I b+1)) := by rw [configuration_value]
    have const : 16*((configuration I b).value+1)=16*(globalWidth I b+1) := by rw [configuration_value]
    simp only [Nat.add_mul] at setup adapt ⊢
    simp only [scalar,const] at adapt ⊢
    omega

/-- Original-input interface for the continuation. Every fixed record and
    every payload word agrees with its original chronological QueryImage. -/
theorem prefix_query_readout (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (ok : (checkedView I b x).value=some v) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166) (img : CertificateImage (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1))), (prefixManifest I b x).value=some (d,H) ∧
      (loadViews x v.headers 16).value=some img.queries ∧
      d.heap.allocatedWords=168 ∧ H.allocatedWords=40 ∧ H.next=11 ∧
      ∃ len : img.queries.length=10, ∀ i : Fin 10,
        let a := img.queries[i.val]'(by rw [len];exact i.isLt)
        ∃ s,(readQuery H d (2^(globalWidth I b+1)) rfl i).value=some ⟨a.hdr,s,advance s a.hdr⟩ ∧
          (readQuery H d (2^(globalWidth I b+1)) rfl i).bitOperations≤417*fee (parserWidth (globalWidth I b+1)) ∧
          advance s a.hdr≤x.words.size ∧
          ∀ j : Fin (22*a.cells.length), ∃ offset : Fin x.words.size,
            offset.val=s+15+j.val ∧
            (arrayWord x.words offset).value=
              (a.cells.flatMap slotFields)[j.val]'(by rw [payload_length];exact j.isLt) := by
  obtain ⟨d,img,H,manifest,allocated,next,parsed,old,backed⟩ := (prefix_manifest_exact I b x).1 v ok
  obtain ⟨d',img',H',prior,_,parsed',_,loaded,_,hist,_,_,_⟩ := retained_manifest I b x v ok
  have eq : (prefixManifest I b x).value=some (d',H') := by
    simp only [prefixManifest,prior,load_at_width_exact,loaded,Option.map_some]
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (manifest.symm.trans eq))
  obtain ⟨safe,ten,_,other,parsedOther,view,frame,_⟩ := checked_view_representation I b x v ok
  have e := Option.some.inj (parsed.symm.trans parsedOther)
  subst other
  obtain ⟨_,dir,store,rep⟩ := (prefix_records_exact I b x).2 v ok
  rw [prior] at store
  cases store
  have len := frame_length frame
  rw [List.length_finRange] at len
  have actual := (retained_counts x d H loaded).1.trans hist
  refine ⟨d,img,H,manifest,old,allocated,actual,next,len,?_⟩
  exact read_query_exact x H d _ rfl v rep img.queries (by rw [view];rfl) backed len

end Ohlc.Continuation



