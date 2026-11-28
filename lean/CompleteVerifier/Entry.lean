import CompleteVerifier.Costs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical
attribute [local irreducible] queryOne outputWork guardedParse gatherScores

theorem frame_step {w : Nat} {large : 12<2^w} {x : External w} {base : Nat} {i : Fin 10}
    {ids : List (Fin 10)} {a : QueryImage w} {as : List (QueryImage w)}
    (framed : Frame large x.words.toList base (i::ids) (a::as)) :
    ParsedHere large i x base a ∧ Frame large x.words.toList (advance base a.hdr) ids as := by
  cases framed with
  | step _ _ _ _ _ rest parsed tail => exact ⟨⟨rest,parsed⟩,tail⟩

/-- Traverse the validated packet headers and advance the physical offset.
    Only successful query checks contribute scores. -/
def queriesWork (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) :
    (base : Nat) → (ids : List (Fin 10)) → (as : List (QueryImage (globalWidth I b+1))) →
    Frame (widened_large (global_large I b)) x.words.toList base ids as → BitWork (Option (List Weight))
  | _,[],[],_ => ⟨some [],32*fee (parserWidth (globalWidth I b+1))⟩
  | base,i::ids,a::as,frame =>
    let F := fee (parserWidth (globalWidth I b+1))
    let first := queryOne I b fit i x trusted base a (frame_step frame).1
    match first.value with
    | none => ⟨none,first.bitOperations+128*F⟩
    | some z =>
      let rest := queriesWork I b fit x trusted (advance base a.hdr) ids as (frame_step frame).2
      ⟨rest.value.map (z::·),first.bitOperations+rest.bitOperations+128*F⟩
  | _,[],_::_,frame => False.elim (by cases frame)
  | _,_::_,[],frame => False.elim (by cases frame)

theorem queries_work_value (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (ids : List (Fin 10)) (as : List (QueryImage (globalWidth I b+1)))
    (framed : Frame (widened_large (global_large I b)) x.words.toList base ids as) :
    (queriesWork I b fit x trusted base ids as framed).value=gatherScores I b fit ids as := by
  induction framed with
  | done => rw [queriesWork,gatherScores]
  | step base i ids a as rest parsed tail ih =>
    rw [queriesWork,query_one_value,gatherScores]
    dsimp only
    cases p : queryCheck I (widened_large (global_large I b)) i a (scoreAt I b fit i) <;>
      simp only [p,Bool.false_eq_true,if_false,Bool.true_eq,if_true,ih]

theorem queries_work_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (ids : List (Fin 10)) (as : List (QueryImage (globalWidth I b+1)))
    (framed : Frame (widened_large (global_large I b)) x.words.toList base ids as) :
    (queriesWork I b fit x trusted base ids as framed).bitOperations≤
      (ids.length+1)*(2*10^18*(scale I b x)^9) := by
  have f := scale_fee I b x
  have f9 := raise_pow (scale_positive I b x) (show 2≤9 by decide)
  induction framed with
  | done =>
    rw [queriesWork]
    simp only [List.length_nil,Nat.zero_add,Nat.one_mul]
    omega
  | step base i ids a as rest parsed tail ih =>
    rw [queriesWork]
    dsimp only
    have one := query_one_cost I b fit i x trusted base a ⟨rest,parsed⟩
    simp only [Nat.add_mul,Nat.one_mul] at ih
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

/-- Arbitrary external arrays enter through physical preflight and strict
    packed parsing. The ten-item dispatch is fixed by the protocol. -/
def runGuarded (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : BitWork Bool :=
  let F := fee (parserWidth (globalWidth I b+1))
  let parsed := guardedParse x
  match h : parsed.value with
  | none => ⟨false,parsed.bitOperations+256*F⟩
  | some img =>
    let checked := guarded_parse_good x img h
    let qs := queriesWork I b fit x checked.1 16 (List.finRange 10) img.queries checked.2.2
    match qs.value with
    | none => ⟨false,parsed.bitOperations+qs.bitOperations+256*F⟩
    | some scores =>
      let out := outputWork (widened_large (global_large I b)) scores img.output
      ⟨out.value,parsed.bitOperations+qs.bitOperations+out.bitOperations+256*F⟩

theorem guarded_value (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (runGuarded I b fit x).value=guarded fit x := by
  rw [←guarded_parsed_exact fit x]
  unfold runGuarded guardedParsed
  dsimp only
  split
  · rename_i h
    simp only [h]
  · rename_i img h
    simp only [h,queries_work_value]
    cases q : gatherScores I b fit (List.finRange 10) img.queries <;> simp only [q,output_work_value]

theorem verifier_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (runGuarded I b fit x).bitOperations≤10^20*(scale I b x)^9 := by
  let s := scale I b x
  let w := globalWidth I b+1
  let F := fee (parserWidth w)
  have f := scale_fee I b x
  have f9 := raise_pow (scale_positive I b x) (show 2≤9 by decide)
  have p9 := raise_pow (scale_positive I b x) (show 3≤9 by decide)
  have p := guarded_parse_polynomial x
  have p' := Nat.le_trans p (Nat.mul_le_mul_left 10000000000
    (Nat.pow_le_pow_left (show w+x.words.size+1≤s by unfold s scale w; omega) 3))
  change _≤524288*s^2 at f
  change s^2≤s^9 at f9
  change s^3≤s^9 at p9
  change _≤10^20*s^9
  unfold runGuarded
  dsimp only
  split
  · dsimp only
    omega
  · rename_i img parsed
    have frame := guarded_parse_good x img parsed
    let qs := queriesWork I b fit x frame.1 16 (List.finRange 10) img.queries frame.2.2
    have q := queries_work_cost I b fit x frame.1 16 (List.finRange 10) img.queries frame.2.2
    change qs.bitOperations≤11*(2*10^18*s^9) at q
    dsimp only [qs,frame] at q
    split
    · dsimp only
      omega
    · rename_i scores pass
      have eq := queries_work_value I b fit x frame.1 16 (List.finRange 10) img.queries frame.2.2
      change qs.value=_ at eq
      have len : scores.length≤10 := by
        rw [pass] at eq
        simp only [(gather_scores_exact I b fit _ _ _ eq.symm).1,List.length_map,List.length_finRange,Nat.le_refl]
      have out := output_work_cost (widened_large (global_large I b)) scores img.output len
      have coeff : 8*w+3688≤3688*s := by unfold s scale w; omega
      have out' := Nat.le_trans out (Nat.mul_le_mul coeff f)
      change _≤(3688*s)*(524288*s^2) at out'
      rw [Nat.mul_mul_mul_comm,show s*s^2=s^3 by rw [Nat.pow_succ s 2,Nat.mul_comm]] at out'
      dsimp only
      omega

end Ohlc.CompleteVerifier




