import SingleQuery.Entry
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation
attribute [local irreducible] globalWidth parserWidth

theorem parsed_query_agreement (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (len : img.queries.length=10) (base : Nat) (trust : BoundaryOK x),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      ∃ here : ParsedHere (widened_large (global_large I b)) i x base a,
        (prefixManifest I b x).value=some (d,H) ∧
        (guardedParse x).value=some img ∧
        (evaluateRead I b fit i x H d (2^(globalWidth I b+1)) rfl
          (fee (parserWidth (globalWidth I b+1)))).value=
          (queryOne I b fit i x trust base a here).value := by
  obtain ⟨d,H,img,q,trust,len,manifest,parsed,read,header,ending,valid,here⟩ :=
    stored_input_exact I b x v ok i
  have record : q=⟨img.queries[i.val].hdr,q.base,advance q.base img.queries[i.val].hdr⟩ := by
    cases q with
    | mk h start stop =>
      change h=img.queries[i.val].hdr at header
      change stop=advance start img.queries[i.val].hdr at ending
      rw [header,ending]
  refine ⟨d,H,img,len,q.base,trust,here,manifest,parsed,?_⟩
  exact evaluate_read_exact I b fit i x H d _ rfl _ trust q.base _ here (read.trans (congrArg some record))

end Ohlc.SingleQuery


