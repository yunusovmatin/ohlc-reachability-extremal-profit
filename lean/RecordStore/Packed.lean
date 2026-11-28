import RecordStore.Walk
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

structure Report (q : Nat) where
  value : Option (Bank q 166)
  committed : Nat
  historyWords : Nat
  bitVisits : Nat
  bitOperations : Nat

def packedRecords {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w) :
    Report (parserWidth w) :=
  let q := parserWidth w
  let a := outputAt x cap
  match a.value with
  | none => ⟨none,0,a.allocated,0,a.bitOperations+64*fee q⟩
  | some o =>
    let dir := initialDirectory w
    let put := copyInto o dir.value 0 (by decide) 16 (by decide)
    let r := walk x large cap ce (List.finRange 10) 0 16 (by simp) put.value
    ⟨if r.accepted then some r.bank else none,r.used,
      a.allocated+dir.value.heap.allocatedWords+r.headerWords+24*r.slotVisits,r.slotVisits,
      a.bitOperations+dir.bitOperations+put.bitOperations+r.bitOperations+64*fee q⟩

theorem output_at_cost {w : Nat} (x : Array (Word w)) (cap : Nat) :
    (outputAt x cap).bitOperations≤402*fee (parserWidth w) ∧ (outputAt x cap).allocated≤18 := by
  unfold outputAt
  dsimp only
  split
  · rename_i h
    have b := bank_cost x 16 0 (by omega) (by decide)
    change _≤77*fee (parserWidth w) at b
    have ck := output_checks_cost (bankOf x 16 0 (by omega) (by decide)).value cap w id
    change (outputChecks (parserWidth w) cap w (field (bankOf x 16 0 (by omega) (by decide)).value)).bitOperations=_ at ck
    dsimp only
    rw [ck]
    exact ⟨by omega,Nat.le_refl _⟩
  · exact ⟨Nat.mul_le_mul_right _ (by decide),Nat.zero_le _⟩

theorem packed_records_cost {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w) :
    let r := packedRecords x large cap ce
    r.bitOperations≤(24340*x.size+9100)*fee (parserWidth w) ∧
    r.historyWords≤356+240*x.size ∧ r.committed≤10 ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168) := by
  dsimp only [packedRecords]
  obtain ⟨oc,ow⟩ := output_at_cost x cap
  split
  · dsimp only
    refine ⟨?_,by omega,Nat.zero_le _,?_⟩
    · simp only [Nat.add_mul]; omega
    · intro d e; cases e
  · rename_i o found
    let init := initialDirectory w
    let put := copyInto o init.value 0 (by decide) 16 (by decide)
    let r := walk x large cap ce (List.finRange 10) 0 16 (by simp) put.value
    have t := walk_counters x large cap ce (List.finRange 10) 0 16 (by simp) put.value
    dsimp only at t
    obtain ⟨_,used,words,mem,slots,cost⟩ := t
    have initCost := initial_directory_cost w
    have putCost := copy_into_cost o init.value 0 (by decide) 16 (by decide)
    have initSize := initial_directory_words w
    have putSize := (copy_into_owner o init.value 0 (by decide) 16 (by decide)).2.2
    change put.bitOperations=228*fee (parserWidth w) at putCost
    change init.value.heap.allocatedWords=168 at initSize
    change put.value.heap.allocatedWords=init.value.heap.allocatedWords at putSize
    change r.bank.heap.allocatedWords=put.value.heap.allocatedWords at mem
    change r.used≤0+(List.finRange 10).length at used
    change r.headerWords≤17*(List.finRange 10).length at words
    change r.slotVisits≤(List.finRange 10).length*x.size at slots
    change r.bitOperations≤_ at cost
    rw [List.length_finRange,show (2434*x.size+778)*10+32=24340*x.size+7812 by omega] at cost
    simp only [List.length_finRange,Nat.zero_add] at used words slots
    change _+init.bitOperations+put.bitOperations+r.bitOperations+64*fee _≤_ ∧
      _+init.value.heap.allocatedWords+r.headerWords+24*r.slotVisits≤_ ∧ r.used≤_ ∧
      (∀ d,(if r.accepted then some r.bank else none)=some d → _)
    change init.bitOperations≤_ at initCost
    refine ⟨?_,by omega,used,?_⟩
    · simp only [Nat.add_mul] at cost ⊢
      omega
    · intro d h
      split at h
      · cases h
        exact mem.trans (putSize.trans initSize)
      · cases h

def OutputWords {w q : Nat} (dst : Bank q 166) (p : OutputPacket w) : Prop :=
  ∀ j : Fin 16, ∀ i : Fin 166, i.val=j.val →
    (raw dst i).value.val=((outputFields p)[j.val]'(by rw [output_fields_length];exact j.isLt)).val

def DirectoryRep {w q : Nat} (dst : Bank q 166) (v : View w) : Prop :=
  OutputWords dst v.output ∧ HeaderWords dst 0 v.headers

theorem output_packet_word {w : Nat} (g : Fin 16 → Word w) (j : Fin 16) :
    (outputFields (outputPacket g))[j.val]'(by rw [output_fields_length];exact j.isLt)=g j := by
  have e : outputFields (outputPacket g)=List.ofFn g := rfl
  simp only [e,List.getElem_ofFn]

theorem packed_records_exact {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w) :
    let r := packedRecords x large cap ce
    r.value.isSome=(checkPackedAt x large cap ce).value.isSome ∧
    ∀ v, (checkPackedAt x large cap ce).value=some v →
      r.committed=10 ∧ ∃ d,r.value=some d ∧ DirectoryRep d v := by
  dsimp only
  have z := output_at_refines x large cap ce
  unfold packedRecords checkPackedAt
  by_cases h : 16≤x.size
  · simp only [dif_pos h] at z ⊢
    rw [z.1,z.2]
    let p := outputPacket (sourceFields x 16 0 (by omega))
    by_cases yes : outputGate large cap ce p=true
    · simp only [p,if_pos yes]
      let o := (bankOf x 16 0 (by omega) (by decide)).value
      let put := copyInto o (initialDirectory w).value 0 (by decide) 16 (by decide)
      let r := walk x large cap ce (List.finRange 10) 0 16 (by simp) put.value
      let qs := checkQueriesAt x large cap ce (List.finRange 10) 16
      have facts := walk_exact x large cap ce (List.finRange 10) 0 16 (by simp) put.value
      dsimp only at facts
      change r.accepted=qs.value.isSome ∧ _ at facts
      change (if r.accepted then some r.bank else none).isSome=(qs.value.map (fun a=>(⟨p,a⟩ : View w))).isSome ∧ _
      constructor
      · rw [facts.1,Option.isSome_map]
        cases qs.value <;> rfl
      · intro v found
        change qs.value.map (fun a=>(⟨p,a⟩ : View w))=some v at found
        cases e : qs.value with
        | none => rw [e] at found; cases found
        | some headers =>
          rw [e] at found
          have eq : (⟨p,headers⟩ : View w)=v := Option.some.inj found
          subst v
          obtain ⟨committed,rep⟩ := facts.2 headers e
          have ryes : r.accepted=true := facts.1.trans (by rw [e]; rfl)
          change r.used=10 ∧ ∃ d,(if r.accepted then some r.bank else none)=some d ∧ _
          refine ⟨by simpa only [List.length_finRange,Nat.zero_add] using committed,
            r.bank,by rw [if_pos ryes],?_,rep⟩
          intro j i ji
          have small := j.isLt
          have unchanged := walk_preserves_prefix x large cap ce (List.finRange 10) 0 16 (by simp)
            put.value i (by omega)
          change (raw r.bank i).value.val=_
          rw [unchanged]
          unfold put
          rw [copy_into_values,dif_pos (by omega)]
          have eI : (⟨i.val-0,by omega⟩ : Fin 16)=j := Fin.ext (by dsimp only;omega)
          rw [eI,bank_word,output_packet_word]
          rfl
    · simp only [p,if_neg yes,Option.isSome_none,true_and]
      intro v e
      cases e
  · simp only [dif_neg h] at z ⊢
    rw [z]
    exact ⟨rfl,by intro v e; cases e⟩

end Ohlc.RecordStore



