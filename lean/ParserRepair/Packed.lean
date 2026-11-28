import ParserRepair.Query
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def queriesAt {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w) :
    List (Fin 10) → Nat → BitWork (Option (List (QueryImage w)))
  | [],base => ⟨if x.size≤base then some [] else none,32*fee (parserWidth w)⟩
  | id::ids,base =>
    let q := queryAt x large cap eq id base
    let fixed := q.bitOperations+128*fee (parserWidth w)
    match q.value with
    | none => ⟨none,fixed⟩
    | some a =>
      let rest := queriesAt x large cap eq ids (advance base a.hdr)
      ⟨rest.value.map (a::·),fixed+rest.bitOperations⟩

def closedQueries {w : Nat} :
    Option (List (QueryImage w) × List (Word w)) → Option (List (QueryImage w))
  | some (as,[]) => some as
  | _ => none

theorem closed_cons {w : Nat} (a : QueryImage w)
    (q : Option (List (QueryImage w) × List (Word w))) :
    closedQueries (q.map (fun (as,rest) => (a::as,rest)))=(closedQueries q).map (a::·) := by
  cases q with
  | none => rfl
  | some p =>
    obtain ⟨as,rest⟩ := p
    cases rest <;> rfl

theorem queries_at_value {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (ids : List (Fin 10)) (base : Nat) :
    (queriesAt x large cap eq ids base).value=closedQueries (takePackedQueries large ids (x.toList.drop base)) := by
  induction ids generalizing base with
  | nil =>
    rw [queriesAt,takePackedQueries]
    dsimp only
    by_cases h : x.size≤base
    · have empty : x.toList.drop base=[] := List.drop_eq_nil_iff.mpr (by simpa only [Array.length_toList] using h)
      rw [if_pos h,empty]; rfl
    · have nonempty : x.toList.drop base≠[] := by
        intro he
        have := List.drop_eq_nil_iff.mp he
        rw [Array.length_toList] at this
        exact h this
      rw [if_neg h]
      cases hd : x.toList.drop base with
      | nil => exact False.elim (nonempty hd)
      | cons a as => rfl
  | cons id ids ih =>
    rw [queriesAt,takePackedQueries]
    dsimp only
    rw [query_at_value]
    cases read : takePackedQuery large id (x.toList.drop base) with
    | none => rfl
    | some a =>
      obtain ⟨img,tail⟩ := a
      have drop := query_drop large id x.toList tail base img read
      simp only [Option.map_some]
      rw [closed_cons,←drop,←ih]

theorem queries_at_cost {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (ids : List (Fin 10)) (base : Nat) :
    (queriesAt x large cap eq ids base).bitOperations≤
      ((2430*x.size+4528)*ids.length+32)*fee (parserWidth w) := by
  induction ids generalizing base with
  | nil => exact Nat.le_refl _
  | cons id ids ih =>
    have one := query_at_cost x large cap eq id base
    rw [queriesAt]
    dsimp only
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]
    simp only [Nat.add_mul] at one
    split
    · dsimp only; omega
    · rename_i img _
      have tail := ih (advance base img.hdr)
      simp only [Nat.add_mul] at tail
      dsimp only; omega

def outputGate {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : OutputPacket w) : Bool :=
  decide (p.version.val=1 ∧ p.width.val=w ∧ p.queries.val=10 ∧
    p.markedLoId.val≤10 ∧ p.markedHiId.val≤10 ∧ p.quotaLoId.val≤10 ∧ p.quotaHiId.val≤10 ∧
    p.results.empty.val≤1) &&
  (weightBound large cap eq p.results.markedLo).isSome &&
  (weightBound large cap eq p.results.markedHi).isSome &&
  (weightBound large cap eq p.results.quotaLo).isSome &&
  (weightBound large cap eq p.results.quotaHi).isSome

theorem output_gate_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (p : OutputPacket w) : outputGate large cap eq p=true ↔ OutputOK large p := by
  simp only [outputGate,OutputOK,weight_bound_exact,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def packedAt {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w) :
    BitWork (Option (CertificateImage w)) :=
  let F := fee (parserWidth w)
  if backed : 16≤x.size then
    let block := readBlock x 16 0 (by omega)
    let fixed := block.bitOperations+8192*F
    match outputOfFields block.value with
    | none => ⟨none,fixed⟩
    | some out =>
      if outputGate large cap eq out then
        let qs := queriesAt x large cap eq (List.finRange 10) 16
        ⟨qs.value.map (fun a=>⟨out,a⟩),fixed+qs.bitOperations⟩
      else ⟨none,fixed⟩
  else ⟨none,32*F⟩

theorem packed_at_value {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) : (packedAt x large cap eq).value=parsePacked large x.toList := by
  unfold packedAt parsePacked
  by_cases enough : 16≤x.size
  · have take := read_block_at x 16 0 (by omega : 0+16≤x.size)
    simp only [Nat.zero_add,List.drop_zero] at take
    simp only [dif_pos enough,take]
    cases e : outputOfFields (readBlock x 16 0 (by omega)).value with
    | none => rfl
    | some out =>
      simp only [output_gate_exact]
      by_cases ok : OutputOK large out
      · simp only [if_pos ok,queries_at_value]
        cases takePackedQueries large (List.finRange 10) (x.toList.drop 16) with
        | none => rfl
        | some p =>
          obtain ⟨qs,rest⟩ := p
          cases rest <;> rfl
      · simp only [if_neg ok]
  · have absent := read_block_absent x 16 0 (by decide) (by omega : ¬0+16≤x.size)
    simp only [List.drop_zero] at absent
    simp only [dif_neg enough,absent]

theorem packed_at_cost {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) :
    (packedAt x large cap eq).bitOperations≤(24300*x.size+54000)*fee (parserWidth w) := by
  have query := queries_at_cost x large cap eq (List.finRange 10) 16
  rw [List.length_finRange, show (2430*x.size+4528)*10+32=24300*x.size+45312 by omega] at query
  simp only [Nat.add_mul] at query
  unfold packedAt
  dsimp only
  split
  · rename_i backed
    have block := read_block_cost x 16 0 (by omega)
    change _≤284*fee (parserWidth w) at block
    split
    · dsimp only; simp only [Nat.add_mul]; omega
    · split <;> dsimp only <;> simp only [Nat.add_mul] <;> omega
  · dsimp only; simp only [Nat.add_mul]; omega

end Ohlc.ParserRepair





