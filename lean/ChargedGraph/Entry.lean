import ChargedGraph.Metadata
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation SingleQuery

def readQueryCached (I : Instance) (b : Nat)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (i : Fin 10)
    (w : Nat) (same : w=globalWidth I b) : BitWork (Option (QueryRef (globalWidth I b+1))) :=
  let width : w+1=globalWidth I b+1 := congrArg (·+1) same
  let pool := cast (congrArg (fun k=>Heap (parserWidth k)) width.symm) H
  let dir := cast (congrArg (fun k=>Bank (parserWidth k) 166) width.symm) d
  let out := Continuation.readQuery (w:=w+1) pool dir cap (ce.trans (congrArg (2^·) width.symm)) i
  cast (congrArg (fun k=>BitWork (Option (QueryRef k))) width) out

theorem read_query_cached_exact (I : Instance) (b : Nat)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (i : Fin 10) (w : Nat) (same : w=globalWidth I b) :
    readQueryCached I b H d cap ce i w same=Continuation.readQuery (w:=globalWidth I b+1) H d cap ce i := by
  subst w
  rfl

def evaluateCached (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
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
      let out := headerCached I b fit i x q.base q.header (bounds.1 ▸ bounds.2.1) (ce ▸ bounds.2.2) w same
      ⟨out.value,fixed+out.bitOperations⟩
    else ⟨none,fixed⟩

theorem evaluate_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (ce : cap=2^(globalWidth I b+1)) (F w : Nat) (same : w=globalWidth I b) :
    evaluateCached I b fit i x H d cap ce F w same=evaluateRead I b fit i x H d cap ce F := by
  unfold evaluateCached evaluateRead
  dsimp only
  simp only [read_query_cached_exact]
  cases (Continuation.readQuery (w:=globalWidth I b+1) H d cap ce i).value with
  | none => rfl
  | some q => simp only [header_cached_exact]

def readCached (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) : BitWork (Option Weight) :=
  let c := configuration I b
  let w := c.value+1
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let out := evaluateCached I b fit i x H d cap.value (by
    rw [double_value,Nat.one_mul]
    change 2^((configuration I b).value+1)=_
    rw [configuration_value]) (fee q) c.value (configuration_value I b)
  ⟨out.value,c.bitOperations+cap.bitOperations+out.bitOperations+16*fee q⟩

theorem read_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    readCached I b fit i x H d=readConfigured I b fit i x H d := by
  unfold readCached readConfigured
  dsimp only
  simp only [evaluate_cached_exact]

theorem cached_parser_agreement (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (len : img.queries.length=10) (base : Nat) (trust : BoundaryOK x),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      ∃ here : ParsedHere (widened_large (global_large I b)) i x base a,
        (prefixManifest I b x).value=some (d,H) ∧
        (guardedParse x).value=some img ∧
        (readCached I b fit i x H d).value=(queryOne I b fit i x trust base a here).value := by
  obtain ⟨d,H,img,len,base,trust,here,manifest,parsed,exactly⟩ :=
    configured_parser_query_agreement I b fit x v ok i
  exact ⟨d,H,img,len,base,trust,here,manifest,parsed,by rw [read_cached_exact];exact exactly⟩

end Ohlc.ChargedGraph



