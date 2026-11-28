import SingleQuery.FromParser
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation
attribute [local irreducible] globalWidth parserWidth evaluateRead

/-- The entry computes its own capacity and fee from a measured configuration.
    Its inner graph preparations still have the open width-audit obligation. -/
def readConfigured (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) : BitWork (Option Weight) :=
  let c := configuration I b
  let w := c.value+1
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let out := evaluateRead I b fit i x H d cap.value (by
    rw [double_value,Nat.one_mul]
    change 2^((configuration I b).value+1)=_
    rw [configuration_value]) (fee q)
  ⟨out.value,c.bitOperations+cap.bitOperations+out.bitOperations+16*fee q⟩

theorem read_configured_value (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    (readConfigured I b fit i x H d).value =
      (evaluateRead I b fit i x H d (2^(globalWidth I b+1)) rfl (fee (parserWidth (globalWidth I b+1)))).value := by
  unfold readConfigured
  dsimp only
  have w : (configuration I b).value+1=globalWidth I b+1 := congrArg (·+1) (configuration_value I b)
  have h : ∀ cap (eq : cap=2^(globalWidth I b+1)) F,
      F=fee (parserWidth (globalWidth I b+1)) →
      (evaluateRead I b fit i x H d cap eq F).value =
        (evaluateRead I b fit i x H d (2^(globalWidth I b+1)) rfl F).value := by
    intro cap eq F _
    subst cap
    rfl
  have scalar := congrArg (fun q=>fee (parserWidth q)) w
  let cap := doubleWork (parserWidth ((configuration I b).value+1)) ((configuration I b).value+1) 1 0
  have ce : cap.value=2^(globalWidth I b+1) := by dsimp only [cap]; rw [double_value,Nat.one_mul,w]
  have out := h cap.value ce _ scalar
  exact out.trans (congrArg (fun F=>(evaluateRead I b fit i x H d (2^(globalWidth I b+1)) rfl F).value) scalar)

theorem configured_parser_query_agreement (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (len : img.queries.length=10) (base : Nat) (trust : BoundaryOK x),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      ∃ here : ParsedHere (widened_large (global_large I b)) i x base a,
        (prefixManifest I b x).value=some (d,H) ∧
        (guardedParse x).value=some img ∧
        (readConfigured I b fit i x H d).value=(queryOne I b fit i x trust base a here).value := by
  obtain ⟨d,H,img,len,base,trust,here,manifest,parsed,agree⟩ := parsed_query_agreement I b fit x v ok i
  exact ⟨d,H,img,len,base,trust,here,manifest,parsed,(read_configured_value I b fit i x H d).trans agree⟩

end Ohlc.SingleQuery


