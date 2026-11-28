import ParserRepair.Payload
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def headerGate {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (i : Fin 10) (h : QueryHeader w) : Bool :=
  decide (h.id.val=i.val ∧ h.component.val=componentNumber (TenStore.componentAt i) ∧
    h.negative.val=(if TenStore.signAt i then 1 else 0) ∧ h.padding.val=1) &&
    (rootBound large cap eq h.dimension.val h.stages.val h.terminal).isSome

theorem header_gate_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (i : Fin 10) (h : QueryHeader w) :
    headerGate large cap eq i h=true ↔ HeaderOK large i h := by
  simp only [headerGate,root_bound_exact,HeaderOK,Bool.and_eq_true,decide_eq_true_eq,and_assoc]

def queryAt {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (i : Fin 10) (base : Nat) : BitWork (Option (QueryImage w)) :=
  let F := fee (parserWidth w)
  if front : base+15≤x.size then
    let block := readBlock x 15 base front
    let fixed := block.bitOperations+4096*F
    match headerOfFields block.value with
    | none => ⟨none,fixed⟩
    | some h =>
      if headerGate large cap eq i h then
        let k := headerCount h
        if extent : base+15+22*k≤x.size then
          let checked := scanSyntax x large cap eq h.dimension.val h.stages.val k (base+15) extent 0
          if checked.value then
            let pack := packSlots x k (base+15) extent
            ⟨pack.value.map (fun slots=>⟨h,slots⟩),fixed+checked.bitOperations+pack.bitOperations⟩
          else ⟨none,fixed+checked.bitOperations⟩
        else ⟨none,fixed⟩
      else ⟨none,fixed⟩
  else ⟨none,32*F⟩

theorem query_at_value {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (i : Fin 10) (base : Nat) :
    (queryAt x large cap eq i base).value=
      (takePackedQuery large i (x.toList.drop base)).map Prod.fst := by
  unfold queryAt takePackedQuery
  by_cases front : base+15≤x.size
  · simp only [dif_pos front,read_block_at x 15 base front]
    cases h : headerOfFields (readBlock x 15 base front).value with
    | none => rfl
    | some hdr =>
      simp only [header_gate_exact]
      by_cases good : HeaderOK large i hdr
      · simp only [if_pos good]
        by_cases extent : base+15+22*headerCount hdr≤x.size
        · simp only [dif_pos extent,scan_syntax_correspondence,scan_slots_value,pack_slots_exact]
          cases old : takePackedSlots (headerCount hdr) (x.toList.drop (base+15)) with
          | none =>
            unfold headerCount StoredKeys.extent at old
            rw [old]
            rfl
          | some p =>
            obtain ⟨ps,rest⟩ := p
            unfold headerCount StoredKeys.extent at old
            rw [old]
            simp only [validSlots,Option.bind_some,Option.map_some]
            cases valid : (decodeCells large hdr.dimension.val hdr.stages.val ps).isSome <;> rfl
        · simp only [dif_neg extent]
          cases old : takePackedSlots (headerCount hdr) (x.toList.drop (base+15)) with
          | none =>
            unfold headerCount StoredKeys.extent at old
            rw [old]
            rfl
          | some p =>
            obtain ⟨ps,rest⟩ := p
            obtain ⟨_,span⟩ := slots_span _ _ _ _ old
            rw [List.length_drop,Array.length_toList] at span
            omega
      · simp only [if_neg good]
        rfl
  · rw [dif_neg front,read_block_absent x 15 base (by decide) front]
    rfl

theorem query_at_cost {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (i : Fin 10) (base : Nat) :
    (queryAt x large cap eq i base).bitOperations≤(2430*x.size+4400)*fee (parserWidth w) := by
  unfold queryAt
  dsimp only
  split
  · rename_i front
    have block := read_block_cost x 15 base front
    change _≤267*fee (parserWidth w) at block
    split
    · dsimp only
      have t := Nat.mul_le_mul_right (fee (parserWidth w)) (show 4400≤2430*x.size+4400 by omega)
      omega
    · rename_i hdr _
      split
      · split
        · rename_i extent
          have cost := scan_syntax_cost x large cap eq hdr.dimension.val hdr.stages.val (headerCount hdr) (base+15) extent 0
          have pack := pack_slots_cost x (headerCount hdr) (base+15) extent
          have units : (3458*headerCount hdr)*fee (parserWidth w)≤(2430*x.size)*fee (parserWidth w) :=
            Nat.mul_le_mul_right _ (by omega)
          have syntaxUnits : (2434*headerCount hdr)*fee (parserWidth w)≤(2430*x.size)*fee (parserWidth w) :=
            Nat.mul_le_mul_right _ (by omega)
          have addUnits : (2434*headerCount hdr)*fee (parserWidth w)+(1024*headerCount hdr)*fee (parserWidth w)=
              (3458*headerCount hdr)*fee (parserWidth w) := by rw [←Nat.add_mul,←Nat.add_mul]
          simp only [Nat.zero_add,Nat.add_mul] at cost pack
          split <;> dsimp only <;> simp only [Nat.add_mul] <;> omega
        · dsimp only
          simp only [Nat.add_mul]
          omega
      · dsimp only
        simp only [Nat.add_mul]
        omega
  · dsimp only
    exact Nat.mul_le_mul_right _ (by omega)

end Ohlc.ParserRepair







