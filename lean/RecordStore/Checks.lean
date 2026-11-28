import RecordStore.Tail
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

structure Check (α : Type) where
  value : Option α
  allocated : Nat
  slotVisits : Nat
  bitOperations : Nat

def outputAt {w : Nat} (x : Array (Word w)) (cap : Nat) : Check (Bank (parserWidth w) 16) :=
  let q := parserWidth w
  if room : 16≤x.size then
    let block := bankOf x 16 0 (by omega) (by decide)
    let test := outputChecks q cap w (field block.value)
    ⟨if test.value then some block.value else none,18,0,
      block.bitOperations+test.bitOperations+32*fee q⟩
  else ⟨none,0,0,32*fee q⟩

structure ReadyHeader (q : Nat) where
  bank : Bank q 15
  next : Nat

def headerAt {w : Nat} (x : Array (Word w))
    (cap : Nat) (id : Fin 10) (base : Nat) : Check (ReadyHeader (parserWidth w)) :=
  let q := parserWidth w
  if room : base+15≤x.size then
    let block := bankOf x 15 base room (by decide)
    let test := headerChecks q cap id (field block.value)
    let fixed := block.bitOperations+test.bitOperations+48*fee q
    if test.value then
      let n := field block.value 4
      let d := field block.value 5
      let k := (d.value+2)*(n.value*n.value)
      let next := base+15+22*k
      let fixed := fixed+n.bitOperations+d.bitOperations+96*fee q
      if physical : next≤x.size then
        let run := scanTail x cap n.value d.value k (base+15) physical 0 0
        ⟨if run.accepted then some ⟨block.value,next⟩ else none,17,run.visited,fixed+run.bitOperations⟩
      else ⟨none,17,0,fixed⟩
    else ⟨none,17,0,fixed⟩
  else ⟨none,0,0,32*fee q⟩

theorem output_at_refines {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) :
    if h : 16≤x.size then
      let p := outputPacket (sourceFields x 16 0 (by omega))
      (outputAt x cap).value=(if outputGate large cap eq p then
        some (bankOf x 16 0 (by omega) (by decide)).value else none) ∧
      outputOfFields (readBlock x 16 0 (by omega)).value=some p
    else (outputAt x cap).value=none := by
  by_cases h : 16≤x.size
  · simp only [dif_pos h]
    have test := output_checks_exact large cap eq (parserWidth w)
      (field (bankOf x 16 0 (by omega) (by decide)).value)
      (sourceFields x 16 0 (by omega)) (fun i => bank_word x 16 0 (by omega) (by decide) i)
    simp only [outputAt,dif_pos h,test,source_field_list,output_packet_exact,and_self]
  · simp only [dif_neg h,outputAt]

theorem header_at_refines {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (id : Fin 10) (base : Nat) :
    ((headerAt x cap id base).value.isSome=(checkQueryAt x large cap eq id base).value.isSome) ∧
    (∀ hd, (checkQueryAt x large cap eq id base).value=some hd →
      ∃ h : base+15≤x.size,
        (headerAt x cap id base).value=
          some ⟨(bankOf x 15 base h (by decide)).value,advance base hd⟩ ∧
        hd=headerPacket (sourceFields x 15 base h)) := by
  by_cases h : base+15≤x.size
  · let g := sourceFields x 15 base h
    let p := headerPacket g
    let b := bankOf x 15 base h (by decide)
    have wire : ∀ i,(field b.value i).value=(g i).val := fun i=>bank_word x 15 base h (by decide) i
    have gate := header_checks_exact large cap eq (parserWidth w) id (field b.value) g wire
    have read := congrArg headerOfFields (source_field_list x 15 base h)
    rw [header_packet_exact] at read
    change headerOfFields (readBlock x 15 base h).value=some p at read
    unfold headerAt checkQueryAt
    simp only [scan_tail_zero]
    simp only [dif_pos h,read]
    change (headerChecks (parserWidth w) cap id (field (bankOf x 15 base h (by decide)).value)).value=headerGate large cap eq id p at gate
    rw [gate]
    by_cases ok : headerGate large cap eq id p=true
    · simp only [if_pos ok]
      have n : (field (bankOf x 15 base h (by decide)).value 4).value=p.dimension.val := wire 4
      have d : (field (bankOf x 15 base h (by decide)).value 5).value=p.stages.val := wire 5
      simp only [n,d,headerCount,StoredKeys.extent]
      split
      · rename_i physical
        rw [scan_records_exact x large cap eq _ _ _ _ physical 0]
        split
        · simp only [Option.isSome_some,Option.some.injEq,true_and]
          intro hd e
          subst hd
          exact ⟨h,rfl,rfl⟩
        · simp only [Option.isSome_none]
          refine ⟨trivial,?_⟩
          intro hd bad; cases bad
      · try simp only [Option.isSome_none]
        refine ⟨trivial,?_⟩
        intro hd bad; cases bad
    · simp only [if_neg ok,Option.isSome_none]
      refine ⟨trivial,?_⟩
      intro hd bad; cases bad
  · simp only [headerAt,checkQueryAt,dif_neg h,Option.isSome_none]
    refine ⟨trivial,?_⟩
    intro hd bad; cases bad

theorem header_at_cost {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (id : Fin 10) (base : Nat) :
    (headerAt x cap id base).bitOperations≤(2434*x.size+500)*fee (parserWidth w) := by
  unfold headerAt
  simp only [scan_tail_zero]
  split
  · rename_i room
    have a := bank_cost x 15 base room (by decide)
    change _≤73*fee (parserWidth w) at a
    rw [header_checks_cost]
    split
    · split
      · rename_i phys
        have run := (scan_records_bounds x cap
          (field (bankOf x 15 base room (by decide)).value 4).value
          (field (bankOf x 15 base room (by decide)).value 5).value _ (base+15) phys).2.2.1
        let k := (((field (bankOf x 15 base room (by decide)).value 5).value+2)*
          ((field (bankOf x 15 base room (by decide)).value 4).value*
           (field (bankOf x 15 base room (by decide)).value 4).value))
        change base+15+22*k≤x.size at phys
        have mono := Nat.mul_le_mul_right (fee (parserWidth w))
          (show 2165*k+16≤2434*x.size+16 by omega)
        change _≤(2165*k+16)*fee (parserWidth w) at run
        have bound := Nat.le_trans run mono
        simp only [field,raw,readWord,Nat.add_mul] at bound ⊢
        omega
      · simp only [field,raw,readWord,Nat.add_mul]; omega
    · dsimp only; simp only [Nat.add_mul]; omega
  · dsimp only; simp only [Nat.add_mul]; omega

theorem header_slot_visits {w : Nat} (x : Array (Word w)) (cap : Nat) (id : Fin 10) (base : Nat) :
    (headerAt x cap id base).slotVisits≤x.size := by
  unfold headerAt
  simp only [scan_tail_zero]
  split
  · split
    · split
      · rename_i room good physical
        dsimp only
        have v := (scan_records_bounds x cap (field (bankOf x 15 base room (by decide)).value 4).value
          (field (bankOf x 15 base room (by decide)).value 5).value _ (base+15) physical).1
        exact Nat.le_trans v (by omega)
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  · exact Nat.zero_le _

end Ohlc.RecordStore










