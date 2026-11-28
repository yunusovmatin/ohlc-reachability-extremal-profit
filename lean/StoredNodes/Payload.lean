import StoredKeys
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys

theorem slot_fields_inverse {w : Nat} (fields : List (Word w)) (p : SlotPacket w)
    (ok : slotOfFields fields=some p) : fields=slotFields p := by
  unfold slotOfFields at ok
  split at ok
  · cases ok
    rfl
  · cases ok

theorem packed_slots_payload {w : Nat} (k : Nat) (words rest : List (Word w))
    (slots : List (SlotPacket w)) (ok : takePackedSlots k words=some (slots,rest)) :
    words=slots.flatMap slotFields++rest := by
  induction k generalizing words rest slots with
  | zero =>
    change some ([],words)=some (slots,rest) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | succ k ih =>
    rw [takePackedSlots] at ok
    cases block : (takeBlock 22 words).value with
    | none => simp [block] at ok
    | some p =>
      rcases p with ⟨first,tail⟩
      rw [block] at ok
      dsimp only at ok
      cases node : slotOfFields first with
      | none => simp [node] at ok
      | some slot =>
        cases step : takePackedSlots k tail with
        | none => simp [node,step] at ok
        | some result =>
          rcases result with ⟨more,left⟩
          have e : (slot::more,left)=(slots,rest) := by
            simpa only [node,step,Option.map_some,Option.some.injEq] using ok
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
          rw [(take_block_split 22 words first tail block).2,
            slot_fields_inverse first slot node,ih tail left more step]
          simp [List.append_assoc]

theorem packed_query_payload {w : Nat} (large : 12<2^w) (id : Fin 10)
    (words rest : List (Word w)) (a : QueryImage w)
    (ok : takePackedQuery large id words=some (a,rest)) :
    words=headerFields a.hdr++a.cells.flatMap slotFields++rest := by
  unfold takePackedQuery at ok
  cases block : (takeBlock 15 words).value with
  | none => simp [block] at ok
  | some p =>
    rcases p with ⟨front,tail⟩
    rw [block] at ok
    dsimp only at ok
    cases parsed : headerOfFields front with
    | none => simp [parsed] at ok
    | some h =>
      by_cases good : HeaderOK large id h
      · simp only [parsed,if_pos good] at ok
        cases slots : takePackedSlots ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => simp [slots] at ok
        | some p =>
          rcases p with ⟨nodes,left⟩
          rw [slots] at ok
          dsimp only at ok
          split at ok
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
            have frontExact : front=headerFields h := by
              unfold headerOfFields at parsed
              split at parsed
              · cases parsed
                rfl
              · cases parsed
            rw [(take_block_split 15 words front tail block).2,frontExact,
              packed_slots_payload _ tail left nodes slots,List.append_assoc]
          · cases ok
      · simp [parsed,good] at ok

end Ohlc.StoredNodes

