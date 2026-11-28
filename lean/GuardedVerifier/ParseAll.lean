import GuardedVerifier.ParserCost
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

def queriesWork {w : Nat} (large : 12<2^w) :
    List (Fin 10) → List (Word w) → BitWork (Option (List (QueryImage w) × List (Word w)))
  | [],ws => ⟨some ([],ws),4*fee (parserWidth w)⟩
  | i::ids,ws =>
    let head := queryWork large i ws
    match head.value with
    | none => ⟨none,head.bitOperations+12*fee (parserWidth w)⟩
    | some (p,rest) =>
      let tail := queriesWork large ids rest
      ⟨tail.value.map (fun (ps,suffix) => (p::ps,suffix)),
        head.bitOperations+tail.bitOperations+12*fee (parserWidth w)⟩

theorem queries_work_value {w : Nat} (large : 12<2^w) (ids : List (Fin 10)) (ws : List (Word w)) :
    (queriesWork large ids ws).value=takePackedQueries large ids ws := by
  induction ids generalizing ws with
  | nil => rfl
  | cons i ids ih =>
    simp only [queriesWork,takePackedQueries,query_work_value]
    cases h : takePackedQuery large i ws with
    | none => rfl
    | some p =>
      rcases p with ⟨a,rest⟩
      dsimp only
      rw [ih]

theorem query_overhead_bound (a m F : Nat) (h : a≤(600*m+1700)*F) :
    a+12*F≤(600*m+1712)*F := by
  simp only [Nat.add_mul] at h ⊢
  omega

theorem queries_work_cost {w : Nat} (large : 12<2^w) (ids : List (Fin 10)) (ws : List (Word w)) :
    (queriesWork large ids ws).bitOperations≤
      ((600*ws.length+1712)*ids.length+4)*fee (parserWidth w) := by
  induction ids generalizing ws with
  | nil => simp [queriesWork]
  | cons i ids ih =>
    let F := fee (parserWidth w)
    have head := query_work_cost large i ws
    have restEq : (600*ws.length+1712)*(ids.length+1)+4=
        (600*ws.length+1712)*ids.length+4+(600*ws.length+1712) := by
      rw [Nat.mul_add,Nat.mul_one]
      omega
    simp only [queriesWork,List.length_cons,restEq]
    cases h : (queryWork large i ws).value with
    | none =>
      have bound : (queryWork large i ws).bitOperations+12*F≤(600*ws.length+1712)*F := by
        change (queryWork large i ws).bitOperations≤(600*ws.length+1700)*F at head
        simp only [Nat.add_mul] at head ⊢
        omega
      exact Nat.le_trans bound (Nat.mul_le_mul_right _ (by omega))
    | some p =>
      rcases p with ⟨a,rest⟩
      have original : takePackedQuery large i ws=some (a,rest) :=
        (query_work_value large i ws).symm.trans h
      have restSize := query_rest_bound large i ws a rest original
      have tail : (queriesWork large ids rest).bitOperations≤
          ((600*ws.length+1712)*ids.length+4)*F := by
        refine Nat.le_trans (ih rest) (Nat.mul_le_mul_right _ ?_)
        exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
      have headBound := query_overhead_bound _ ws.length F head
      change (queryWork large i ws).bitOperations+(queriesWork large ids rest).bitOperations+12*F≤
        ((600*ws.length+1712)*ids.length+4+(600*ws.length+1712))*F
      rw [Nat.add_mul]
      exact Nat.le_trans (Nat.le_of_eq
        (congrArg (fun x : Nat => x+12*F) (Nat.add_comm (queryWork large i ws).bitOperations (queriesWork large ids rest).bitOperations)
          |>.trans (Nat.add_assoc _ _ _))) (Nat.add_le_add tail headBound)

def parseWork {w : Nat} (large : 12<2^w) (ws : List (Word w)) : BitWork (Option (CertificateImage w)) :=
  let head := takeBlock 16 ws
  let base := head.bitOperations+1024*fee (parserWidth w)
  match head.value with
  | none => ⟨none,base⟩
  | some (pre,rest) =>
    match outputOfFields pre with
    | none => ⟨none,base⟩
    | some out =>
      if OutputOK large out then
        let qs := queriesWork large (List.finRange 10) rest
        ⟨(match qs.value with
          | some (xs,[]) => some ⟨out,xs⟩
          | _ => none),base+qs.bitOperations⟩
      else ⟨none,base⟩

theorem parse_work_value {w : Nat} (large : 12<2^w) (ws : List (Word w)) :
    (parseWork large ws).value=parsePacked large ws := by
  simp only [parseWork,parsePacked]
  cases e : (takeBlock 16 ws).value with
  | none => rfl
  | some p =>
    rcases p with ⟨pre,rest⟩
    dsimp only
    cases f : outputOfFields pre with
    | none => rfl
    | some out =>
      dsimp only
      by_cases ok : OutputOK large out
      · simp only [if_pos ok,queries_work_value]
        rfl
      · simp only [if_neg ok]

theorem parse_work_cost {w : Nat} (large : 12<2^w) (ws : List (Word w)) :
    (parseWork large ws).bitOperations≤(6000*ws.length+19000)*fee (parserWidth w) := by
  let F := fee (parserWidth w)
  have front : (takeBlock 16 ws).bitOperations≤196*F :=
    Nat.le_trans (take_block_cost 16 ws)
      (Nat.mul_le_mul (show 12*min 16 ws.length+4≤196 by have h:=Nat.min_le_left 16 ws.length; omega)
        (parser_fee_mono w))
  have fixed : (takeBlock 16 ws).bitOperations+1024*F≤1220*F := by omega
  have allowance : 1220*F≤(6000*ws.length+19000)*F := Nat.mul_le_mul_right _ (by omega)
  unfold parseWork
  dsimp only
  cases e : (takeBlock 16 ws).value with
  | none => exact Nat.le_trans fixed allowance
  | some p =>
    rcases p with ⟨pre,rest⟩
    dsimp only
    cases f : outputOfFields pre with
    | none => exact Nat.le_trans fixed allowance
    | some out =>
      dsimp only
      by_cases ok : OutputOK large out
      · rw [if_pos ok]
        have count := block_tail_bound 16 ws pre rest e
        have tail := queries_work_cost large (List.finRange 10) rest
        rw [List.length_finRange] at tail
        have tailBound : (queriesWork large (List.finRange 10) rest).bitOperations≤(6000*ws.length+17124)*F := by
          exact Nat.le_trans tail (Nat.mul_le_mul_right _ (by omega))
        change (takeBlock 16 ws).bitOperations+1024*F+
          (queriesWork large (List.finRange 10) rest).bitOperations≤(6000*ws.length+19000)*F
        simp only [Nat.add_mul] at tailBound ⊢
        omega
      · rw [if_neg ok]
        exact Nat.le_trans fixed allowance

end Ohlc.GuardedVerifier

