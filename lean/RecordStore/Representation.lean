import RecordStore.Frames
set_option autoImplicit false
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

/-- Physical representation of a fixed decoder result. The result consists
    of offsets in the existing owner, with no additional packet allocation. -/
def RecordRep {w q k : Nat} (r : Bank q k) (fields : List (Word w)) : Prop :=
  fields.length=k ∧ ∀ j : Fin k, ∀ hj : j.val<fields.length,
    (raw r j).value.val=(fields[j.val]'hj).val

theorem block_record_rep {w : Nat} (x : Array (Word w)) (k base : Nat)
    (room : base+k≤x.size) (small : k≤22) :
    RecordRep (bankOf x k base room small).value (readBlock x k base room).value := by
  unfold RecordRep
  rw [source_field_list]
  refine ⟨List.length_ofFn,?_⟩
  intro j hj
  rw [List.getElem_ofFn]
  exact bank_word x k base room small j

theorem output_record_rep {w : Nat} (x : Array (Word w)) (room : 16≤x.size) :
    let g := sourceFields x 16 0 (by omega)
    let r := (bankOf x 16 0 (by omega) (by decide)).value
    RecordRep r (outputFields (outputPacket g)) ∧
      outputOfFields (readBlock x 16 0 (by omega)).value=some (outputPacket g) := by
  have e : outputFields (outputPacket (sourceFields x 16 0 (by omega)))=
      List.ofFn (sourceFields x 16 0 (by omega)) := rfl
  dsimp only
  rw [e,←source_field_list x 16 0 (by omega)]
  exact ⟨block_record_rep x 16 0 (by omega) (by decide),
    by rw [source_field_list,output_packet_exact]⟩

theorem header_record_rep {w : Nat} (x : Array (Word w)) (base : Nat) (room : base+15≤x.size) :
    let g := sourceFields x 15 base room
    let r := (bankOf x 15 base room (by decide)).value
    RecordRep r (headerFields (headerPacket g)) ∧
      headerOfFields (readBlock x 15 base room).value=some (headerPacket g) := by
  have e : headerFields (headerPacket (sourceFields x 15 base room))=List.ofFn (sourceFields x 15 base room) := rfl
  dsimp only
  rw [e,←source_field_list x 15 base room]
  exact ⟨block_record_rep x 15 base room (by decide),by rw [source_field_list,header_packet_exact]⟩

theorem slot_record_rep {w : Nat} (x : Array (Word w)) (base : Nat) (room : base+22≤x.size) :
    let g := sourceFields x 22 base room
    let r := (bankOf x 22 base room (by decide)).value
    RecordRep r (slotFields (slotPacket g)) ∧
      slotOfFields (readBlock x 22 base room).value=some (slotPacket g) := by
  have e : slotFields (slotPacket (sourceFields x 22 base room))=List.ofFn (sourceFields x 22 base room) := rfl
  dsimp only
  rw [e,←source_field_list x 22 base room]
  exact ⟨block_record_rep x 22 base room (by decide),by rw [source_field_list,slot_packet_exact]⟩

theorem history_capacity {w : Nat} (x : External w) (large : 12<2^w) :
    (parseAt x large).historyWords<2^parserWidth w := by
  let c := doubleWork (parserWidth w) w 1 0
  have eq : c.value=2^w := by unfold c; rw [double_value,Nat.one_mul]
  by_cases good : BoundaryOK x
  · have a := (parse_at_bounds x large).2.1
    exact Nat.lt_of_le_of_lt (Nat.le_trans a (show 356+240*x.words.size≤4096*(x.words.size+1) by omega))
      (scratch_address_space x good large)
  · rw [(parse_at_rejects x large good).2.1]
    exact Nat.two_pow_pos _

theorem rejected_packed_no_reference {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (ce : cap=2^w) (no : (checkPackedAt x large cap ce).value=none) :
    (packedRecords x large cap ce).value=none ∧
    (packedRecords x large cap ce).historyWords*fee (parserWidth w)≤
      (packedRecords x large cap ce).bitOperations := by
  have exact := (packed_records_exact x large cap ce).1
  rw [no] at exact
  have none : (packedRecords x large cap ce).value=none := by
    cases h : (packedRecords x large cap ce).value with
    | none => rfl
    | some d => rw [h] at exact; cases exact
  exact ⟨none,packed_pays_allocations x large cap ce⟩

end Ohlc.RecordStore

