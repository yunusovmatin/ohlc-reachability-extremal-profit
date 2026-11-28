import GuardedVerifier.Parser
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

theorem block_tail_bound {w : Nat} (k : Nat) (ws front rest : List (Word w))
    (e : (takeBlock k ws).value=some (front,rest)) : rest.length≤ws.length := by
  obtain ⟨_,whole⟩ := take_block_split k ws front rest e
  rw [whole,List.length_append]
  omega

theorem query_rest_bound {w : Nat} (large : 12<2^w) (id : Fin 10)
    (ws : List (Word w)) (img : QueryImage w) (rest : List (Word w))
    (pass : takePackedQuery large id ws=some (img,rest)) : rest.length≤ws.length := by
  unfold takePackedQuery at pass
  cases f : (takeBlock 15 ws).value with
  | none => simp [f] at pass
  | some p =>
    rcases p with ⟨pre,tail⟩
    rw [f] at pass
    dsimp only at pass
    cases h : headerOfFields pre with
    | none => simp [h] at pass
    | some hdr =>
      by_cases g : HeaderOK large id hdr
      · simp only [h,if_pos g] at pass
        cases e : takePackedSlots ((hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val)) tail with
        | none => simp [e] at pass
        | some p =>
          rcases p with ⟨slots,remain⟩
          rw [e] at pass
          dsimp only at pass
          split at pass
          · have same := congrArg Prod.snd (Option.some.inj pass)
            obtain ⟨_,n⟩ := slots_span _ tail remain slots e
            have t := block_tail_bound 15 ws pre tail f
            change remain=rest at same
            subst rest
            omega
          · cases pass
      · simp [h,g] at pass

theorem query_work_cost {w : Nat} (large : 12<2^w) (id : Fin 10)
    (ws : List (Word w)) :
    (queryWork large id ws).bitOperations≤(600*ws.length+1700)*fee (parserWidth w) := by
  let F := fee (parserWidth w)
  have front : (takeBlock 15 ws).bitOperations≤184*F :=
    Nat.le_trans (take_block_cost 15 ws)
      (Nat.mul_le_mul (show 12*min 15 ws.length+4≤184 by have h:=Nat.min_le_left 15 ws.length; omega)
        (parser_fee_mono w))
  have fixed : (takeBlock 15 ws).bitOperations+1024*F≤1208*F := by
    change (takeBlock 15 ws).bitOperations≤184*F at front
    omega
  have totalLarge : 1700*F≤(600*ws.length+1700)*F := Nat.mul_le_mul_right _ (by omega)
  unfold queryWork
  dsimp only
  cases e : (takeBlock 15 ws).value with
  | none => exact Nat.le_trans fixed (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) totalLarge)
  | some p =>
    rcases p with ⟨pre,tail⟩
    dsimp only
    cases h : headerOfFields pre with
    | none => exact Nat.le_trans fixed (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) totalLarge)
    | some hdr =>
      dsimp only
      by_cases ok : HeaderOK large id hdr
      · rw [if_pos ok]
        let k := (hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val)
        have tailSize := block_tail_bound 15 ws pre tail e
        have len : (wordLength tail).bitOperations≤(8*ws.length+4)*F := by
          rw [word_length_charge]
          exact Nat.mul_le_mul (by omega) (parser_fee_mono w)
        have cells : (packedSlotsWork k tail).bitOperations≤(32*ws.length+400)*F :=
          Nat.le_trans (packed_slots_work_cost k tail)
            (Nat.mul_le_mul (by omega) (parser_fee_mono w))
        rw [word_length_value]
        by_cases enough : 22*k≤tail.length
        · dsimp only [k] at enough
          rw [if_pos enough]
          cases s : (packedSlotsWork k tail).value with
          | none =>
            change _+1024*F+_+(packedSlotsWork k tail).bitOperations≤_
            simp only [F,Nat.add_mul,Nat.mul_assoc] at fixed len cells ⊢
            omega
          | some q =>
            rcases q with ⟨slots,rest⟩
            have decoded : takePackedSlots k tail=some (slots,rest) :=
              (packed_slots_work_value k tail).symm.trans s
            obtain ⟨l,t⟩ := slots_span k tail rest slots decoded
            have few : slots.length≤ws.length := by omega
            have val := Nat.le_trans (cells_syntax_cost large hdr.dimension.val hdr.stages.val slots)
              (Nat.mul_le_mul_right F (show 512*slots.length+4≤512*ws.length+4 by omega))
            change _+1024*F+_+(packedSlotsWork k tail).bitOperations+
              (cellsSyntaxWork large hdr.dimension.val hdr.stages.val slots).bitOperations≤_
            simp only [F,Nat.add_mul,Nat.mul_assoc] at fixed len cells val ⊢
            omega
        · dsimp only [k] at enough
          rw [if_neg enough]
          change _+1024*F+(wordLength tail).bitOperations≤_
          simp only [F,Nat.add_mul,Nat.mul_assoc] at fixed len ⊢
          omega
      · rw [if_neg ok]
        exact Nat.le_trans fixed (Nat.le_trans (Nat.mul_le_mul_right _ (by decide)) totalLarge)

end Ohlc.GuardedVerifier

