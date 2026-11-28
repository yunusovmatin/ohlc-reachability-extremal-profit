import ChargedProducer.Metadata
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedProducer
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation SingleQuery ChargedGraph

def evaluateObserved (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (same : w=globalWidth I b) :
    BitWork (Option Weight) :=
  let r := readQueryCached I b H d cap ce i w same
  let fixed := r.bitOperations+64*F
  match r.value with
  | none => ⟨none,fixed⟩
  | some q =>
    if bounds : q.ending=advance q.base q.header ∧ q.ending≤x.words.size ∧
        22*headerCount q.header+2<cap then
      let out := headerObserved I b fit i x q.base q.header (bounds.1 ▸ bounds.2.1) (ce ▸ bounds.2.2) w same
      ⟨out.value,fixed+out.bitOperations⟩
    else ⟨none,fixed⟩

theorem evaluate_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (same : w=globalWidth I b) :
    evaluateObserved I b fit i x H d cap ce F w same=evaluateRead I b fit i x H d cap ce F := by
  unfold evaluateObserved evaluateRead
  dsimp only
  simp only [read_query_cached_exact]
  cases (Continuation.readQuery (w:=globalWidth I b+1) H d cap ce i).value with
  | none => rfl
  | some q => simp only [header_observed_exact]

def readObserved (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) : BitWork (Option Weight) :=
  let c := configuration I b
  let w := c.value+1
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let out := evaluateObserved I b fit i x H d cap.value (by
    rw [double_value,Nat.one_mul]
    change 2^((configuration I b).value+1)=_
    rw [configuration_value]) (fee q) c.value (configuration_value I b)
  ⟨out.value,c.bitOperations+cap.bitOperations+out.bitOperations+16*fee q⟩

theorem read_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    readObserved I b fit i x H d=readConfigured I b fit i x H d := by
  unfold readObserved readConfigured
  dsimp only
  simp only [evaluate_observed_exact]

theorem read_observed_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    readObserved I b fit i x H d=ChargedGraph.readCached I b fit i x H d :=
  (read_observed_exact I b fit i x H d).trans (ChargedGraph.read_cached_exact I b fit i x H d).symm

theorem observed_parser_agreement (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (len : img.queries.length=10) (base : Nat) (trust : BoundaryOK x),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      ∃ here : ParsedHere (widened_large (global_large I b)) i x base a,
        (prefixManifest I b x).value=some (d,H) ∧
        (guardedParse x).value=some img ∧
        (readObserved I b fit i x H d).value=(queryOne I b fit i x trust base a here).value := by
  obtain ⟨d,H,img,len,base,trust,here,manifest,parsed,exactly⟩ :=
    configured_parser_query_agreement I b fit x v ok i
  exact ⟨d,H,img,len,base,trust,here,manifest,parsed,by rw [read_observed_exact];exact exactly⟩

end Ohlc.ChargedProducer




