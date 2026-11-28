import PostShape.History
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier RecordStore ParserRepair
open Continuation SingleQuery WitnessCertificate StoredNodes
attribute [local irreducible] readStored readOptional readObserved queryOne globalWidth

theorem stored_single_query_root (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (trust : BoundaryOK x) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) i x base a)
    (read : (Continuation.readQuery H d (2^(globalWidth I b+1)) rfl i).value=
      some ⟨a.hdr,base,advance base a.hdr⟩) :
    let out := readStored I b fit i x H d
    let result := readOptional out.heap (widthPlusThreeLarge I b) out.value
    result.value=(queryOne I b fit i x trust base a here).value ∧
    out.value.val<out.heap.next ∧ out.heap.next<2^(globalWidth I b+3) ∧
    out.heap.allocatedWords=5 ∧
    out.bitOperations+result.bitOperations≤2000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 := by
  dsimp only
  let out := readStored I b fit i x H d
  let result := readOptional out.heap (widthPlusThreeLarge I b) out.value
  let s := scale I b x
  obtain ⟨eq,ptr,live,words,alloc,readCost⟩ := stored_result_core I b fit i x H d
  have same := (congrArg BitWork.value (read_observed_exact I b fit i x H d)).trans
    ((read_configured_value I b fit i x H d).trans
      (evaluate_read_exact I b fit i x H d _ rfl _ trust base a here read))
  refine ⟨eq.trans same,?_,?_,words,?_⟩
  · change out.value.val<out.heap.next
    rw [ptr,live]
    decide
  · change out.heap.next<_
    rw [live]
    have big := widthPlusThreeLarge I b
    omega
  · have f : fee (globalWidth I b+3)≤524288*s^2 :=
      Nat.le_trans (Nat.mul_le_mul_left 2048
        (Nat.pow_le_pow_left (show globalWidth I b+3+3≤parserWidth (globalWidth I b+1)+3 by
          unfold parserWidth
          omega) 2)) (scale_fee I b x)
    have f9 := scale_monomial 524288 2 (by decide) s (scale_positive I b x)
    have c := read_observed_polynomial I b fit i x H d trust base a here read
    have seq : N I+(globalWidth I b+1)+x.words.size+2=s := by unfold s scale; omega
    rw [seq]
    change out.bitOperations+result.bitOperations≤2000000000000000000*s^9
    change result.bitOperations=15*fee (globalWidth I b+3) at readCost
    change out.bitOperations≤_ at alloc
    change (readObserved I b fit i x H d).bitOperations≤1500000000000000000*s^9 at c
    omega

theorem stored_parser_single_query (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (i : Fin 10) :
    ∃ (d : Bank (parserWidth (globalWidth I b+1)) 166)
      (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
      (len : img.queries.length=10) (base : Nat) (trust : BoundaryOK x),
      let a := img.queries[i.val]'(by rw [len];exact i.isLt)
      ∃ here : ParsedHere (widened_large (global_large I b)) i x base a,
        (prefixManifest I b x).value=some (d,H) ∧ (guardedParse x).value=some img ∧
        let out := readStored I b fit i x H d
        let decoded := readOptional out.heap (widthPlusThreeLarge I b) out.value
        decoded.value=(queryOne I b fit i x trust base a here).value ∧
        out.value.val<out.heap.next ∧ out.heap.next<2^(globalWidth I b+3) ∧
        out.heap.allocatedWords=5 ∧
        out.bitOperations+decoded.bitOperations≤2000000000000000000*(N I+(globalWidth I b+1)+x.words.size+2)^9 := by
  obtain ⟨d,H,img,q,trust,len,manifest,parsed,found,header,ending,valid,here⟩ :=
    stored_input_exact I b x v ok i
  have record : q=⟨img.queries[i.val].hdr,q.base,advance q.base img.queries[i.val].hdr⟩ := by
    cases q with
    | mk h start stop =>
      change h=img.queries[i.val].hdr at header
      change stop=advance start img.queries[i.val].hdr at ending
      rw [header,ending]
  exact ⟨d,H,img,len,q.base,trust,here,manifest,parsed,
    stored_single_query_root I b fit i x H d trust q.base _ here (found.trans (congrArg some record))⟩

end Ohlc.PostShape



