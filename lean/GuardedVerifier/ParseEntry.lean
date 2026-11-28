import GuardedVerifier.ParseAll
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

/-- The charged prefix ends at the parsed certificate image. The semantic
    checker is invoked separately by guardedParsed. -/
def guardedParse {I : Instance} {b : Nat} (x : External (globalWidth I b+1)) :
    BitWork (Option (CertificateImage (globalWidth I b+1))) :=
  let words := readExternal x
  match words.value with
  | none => ⟨none,words.bitOperations+8*fee (parserWidth (globalWidth I b+1))⟩
  | some ws =>
    let p := parseWork (widened_large (global_large I b)) ws
    ⟨p.value,words.bitOperations+p.bitOperations+8*fee (parserWidth (globalWidth I b+1))⟩

def guardedParsed {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : Bool :=
  match (guardedParse x).value with
  | none => false
  | some image =>
    match gatherScores I b fit (List.finRange 10) image.queries with
    | none => false
    | some scores => checkOutput (widened_large (global_large I b)) (getScore scores) image.output

attribute [local irreducible] readExternal parseWork verifyPacked gatherScores

theorem guarded_parsed_exact {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : guardedParsed fit x=guarded fit x := by
  by_cases ok : BoundaryOK x
  · simp only [guardedParsed,guardedParse,read_external_good _ ok,parse_work_value,guarded,if_pos ok]
    unfold verifyPacked
    rfl
  · simp only [guardedParsed,guardedParse,read_external_bad _ ok,guarded,if_neg ok]

theorem guarded_parse_rejected_charge {I : Instance} {b : Nat}
    (x : External (globalWidth I b+1)) (bad : ¬ BoundaryOK x) :
    (guardedParse x).value=none ∧
    (guardedParse x).bitOperations=preflightFee x+8*fee (parserWidth (globalWidth I b+1)) := by
  simp only [guardedParse,read_external_bad _ bad,and_self]

theorem guarded_parse_cost {I : Instance} {b : Nat} (x : External (globalWidth I b+1)) :
    let w := globalWidth I b+1
    (guardedParse x).bitOperations≤
      preflightFee x+(6025*x.words.size+19024)*fee (parserWidth w) := by
  let w := globalWidth I b+1
  let F := fee (parserWidth w)
  have rd : (readExternal x).bitOperations≤(25*x.words.size+16)*F+preflightFee x :=
    Nat.le_trans (read_external_cost x) (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (parser_fee_mono w)) _)
  by_cases ok : BoundaryOK x
  · simp only [guardedParse,read_external_good _ ok]
    have p := parse_work_cost (widened_large (global_large I b)) x.words.toList
    rw [Array.length_toList] at p
    change (parseWork _ x.words.toList).bitOperations≤(6000*x.words.size+19000)*F at p
    change (readExternal x).bitOperations+(parseWork _ x.words.toList).bitOperations+8*F≤_
    change _≤preflightFee x+(6025*x.words.size+19024)*F
    simp only [Nat.add_mul,Nat.mul_assoc] at rd p ⊢
    omega
  · rw [(guarded_parse_rejected_charge x ok).2]
    change preflightFee x+8*F≤preflightFee x+(6025*x.words.size+19024)*F
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

end Ohlc.GuardedVerifier

