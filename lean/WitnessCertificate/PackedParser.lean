import WitnessCertificate.VerifierRoot
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena

/-- A word-level reader for the emitted representation. One recursive call
    reads one present word; a forged count cannot drive the empty branch. -/
def takeBlock {w : Nat} : Nat → List (Word w) → BitWork (Option (List (Word w) × List (Word w)))
  | 0,ws => ⟨some ([],ws),4*fee w⟩
  | _+1,[] => ⟨none,4*fee w⟩
  | k+1,x::xs =>
    let r := takeBlock k xs
    ⟨r.value.map (fun (ys,tail) => (x::ys,tail)),r.bitOperations+12*fee w⟩

theorem take_block_cost {w : Nat} (k : Nat) (ws : List (Word w)) :
    (takeBlock k ws).bitOperations≤(12*min k ws.length+4)*fee w := by
  induction k generalizing ws with
  | zero => simp [takeBlock]
  | succ k ih =>
    cases ws with
    | nil => simp [takeBlock]
    | cons x xs =>
      have cost := ih xs
      have mn : min (k+1) (xs.length+1)=min k xs.length+1 := by omega
      simp only [takeBlock,List.length_cons,mn,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      simp only [Nat.add_mul] at cost
      omega

theorem take_block_exact {w : Nat} (pos : 0<w) (k : Nat) (ws : List (Word w)) :
    takeWords w k (wordStream ws)=(takeBlock k ws).value.map (fun (xs,rest) => (xs,wordStream rest)) := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    cases ws with
    | nil =>
      cases w with
      | zero => omega
      | succ w => rfl
    | cons x xs =>
      change takeWords w (k+1) (wordBits w x.val++wordStream xs)=_
      rw [takeWords]
      rw [take_word_append]
      try simp only [Option.map_some]
      rw [ih]
      simp only [takeBlock]
      cases (takeBlock k xs).value <;> rfl

def takePackedSlots {w : Nat} : Nat → List (Word w) →
    Option (List (SlotPacket w) × List (Word w))
  | 0,ws => some ([],ws)
  | k+1,ws =>
    match (takeBlock 22 ws).value with
    | none => none
    | some (front,tail) =>
      match slotOfFields front with
      | none => none
      | some p => (takePackedSlots k tail).map (fun (nodes,rest) => (p::nodes,rest))

theorem take_packed_slots_exact {w : Nat} (pos : 0<w) (k : Nat) (ws : List (Word w)) :
    takeSlots w k (wordStream ws)=(takePackedSlots k ws).map (fun (xs,rest) => (xs,wordStream rest)) := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    simp only [takeSlots,takePackedSlots,take_block_exact pos]
    cases h : (takeBlock 22 ws).value with
    | none => rfl
    | some p =>
      rcases p with ⟨front,tail⟩
      try simp only [Option.map_some]
      cases e : slotOfFields front with
      | none => rfl
      | some slot =>
        try simp only [Option.map_some]
        rw [ih]
        cases takePackedSlots k tail <;> rfl

theorem take_block_split {w : Nat} (k : Nat) (ws front tail : List (Word w))
    (found : (takeBlock k ws).value=some (front,tail)) :
    front.length=k ∧ ws=front++tail := by
  induction k generalizing ws front tail with
  | zero =>
    change some ([],ws)=some (front,tail) at found
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj found)
    exact ⟨rfl,rfl⟩
  | succ k ih =>
    cases ws with
    | nil => cases found
    | cons x xs =>
      cases e : (takeBlock k xs).value with
      | none => simp [takeBlock,e] at found
      | some p =>
        rcases p with ⟨head,rest⟩
        have eq : (x::head,rest)=(front,tail) := by simpa only [takeBlock,e,Option.map_some,Option.some.injEq] using found
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        obtain ⟨len,whole⟩ := ih xs head rest e
        exact ⟨congrArg (·+1) len,congrArg (x::·) whole⟩

def packedSlotsWork {w : Nat} : Nat → List (Word w) →
    BitWork (Option (List (SlotPacket w) × List (Word w)))
  | 0,ws => ⟨some ([],ws),4*fee w⟩
  | k+1,ws =>
    let block := takeBlock 22 ws
    match block.value with
    | none => ⟨none,block.bitOperations+12*fee w⟩
    | some (front,tail) =>
      match slotOfFields front with
      | none => ⟨none,block.bitOperations+128*fee w⟩
      | some p =>
        let next := packedSlotsWork k tail
        ⟨next.value.map (fun (nodes,rest) => (p::nodes,rest)),
          block.bitOperations+next.bitOperations+128*fee w⟩

theorem packed_slots_work_value {w : Nat} (k : Nat) (ws : List (Word w)) :
    (packedSlotsWork k ws).value=takePackedSlots k ws := by
  induction k generalizing ws with
  | zero => rfl
  | succ k ih =>
    simp only [packedSlotsWork,takePackedSlots]
    cases h : (takeBlock 22 ws).value with
    | none => rfl
    | some p =>
      rcases p with ⟨front,tail⟩
      dsimp only
      cases g : slotOfFields front with
      | none => rfl
      | some slot =>
        change Option.map _ (packedSlotsWork k tail).value=_
        rw [ih]

theorem packed_slots_work_cost {w : Nat} (k : Nat) (ws : List (Word w)) :
    (packedSlotsWork k ws).bitOperations≤(32*ws.length+400)*fee w := by
  induction k generalizing ws with
  | zero => exact Nat.mul_le_mul_right _ (by omega)
  | succ k ih =>
    have cost := take_block_cost 22 ws
    have cap : (takeBlock 22 ws).bitOperations≤268*fee w :=
      Nat.le_trans cost (Nat.mul_le_mul_right _ (by have h := Nat.min_le_left 22 ws.length; omega))
    simp only [packedSlotsWork]
    cases e : (takeBlock 22 ws).value with
    | none =>
      have scaled : 400*fee w≤(32*ws.length+400)*fee w := Nat.mul_le_mul_right _ (by omega)
      change (takeBlock 22 ws).bitOperations+12*fee w≤_
      omega
    | some p =>
      rcases p with ⟨front,tail⟩
      obtain ⟨len,whole⟩ := take_block_split 22 ws front tail e
      have extent : ws.length=22+tail.length := by
        have h := congrArg List.length whole
        simpa only [List.length_append,len] using h
      dsimp only
      cases g : slotOfFields front with
      | none =>
        have scaled : 400*fee w≤(32*ws.length+400)*fee w := Nat.mul_le_mul_right _ (by omega)
        change (takeBlock 22 ws).bitOperations+128*fee w≤_
        omega
      | some node =>
        have next := ih tail
        change (takeBlock 22 ws).bitOperations+(packedSlotsWork k tail).bitOperations+128*fee w≤_
        rw [extent]
        simp only [Nat.mul_add,Nat.add_mul] at next ⊢
        omega

def takePackedQuery {w : Nat} (large : 12<2^w) (id : Fin 10) (ws : List (Word w)) :
    Option (QueryImage w × List (Word w)) :=
  match (takeBlock 15 ws).value with
  | none => none
  | some (front,tail) =>
    match headerOfFields front with
    | none => none
    | some h =>
      if HeaderOK large id h then
        match takePackedSlots ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => none
        | some (nodes,rest) =>
          if (decodeCells large h.dimension.val h.stages.val nodes).isSome then some (⟨h,nodes⟩,rest) else none
      else none

theorem take_packed_query_exact {w : Nat} (large : 12<2^w) (id : Fin 10) (ws : List (Word w)) :
    takeQuery large id (wordStream ws)=(takePackedQuery large id ws).map (fun (a,rest) => (a,wordStream rest)) := by
  have pos : 0<w := by cases w <;> simp_all
  simp only [takeQuery,takePackedQuery,take_block_exact pos]
  cases e : (takeBlock 15 ws).value with
  | none => rfl
  | some x =>
    rcases x with ⟨front,tail⟩
    try simp only [Option.map_some]
    cases h : headerOfFields front with
    | none => rfl
    | some p =>
      try simp only [Option.map_some]
      split
      · simp only [take_packed_slots_exact pos]
        cases r : takePackedSlots ((p.stages.val+2)*(p.dimension.val*p.dimension.val)) tail with
        | none => rfl
        | some x =>
          rcases x with ⟨nodes,rest⟩
          try simp only [Option.map_some]
          split <;> first | rfl | simp_all only [if_pos,if_neg,Option.map_some]
      · rfl

def takePackedQueries {w : Nat} (large : 12<2^w) :
    List (Fin 10) → List (Word w) → Option (List (QueryImage w) × List (Word w))
  | [],ws => some ([],ws)
  | id::ids,ws =>
    match takePackedQuery large id ws with
    | none => none
    | some (img,tail) => (takePackedQueries large ids tail).map (fun (xs,rest) => (img::xs,rest))

theorem take_packed_queries_exact {w : Nat} (large : 12<2^w) (ids : List (Fin 10))
    (ws : List (Word w)) :
    takeQueries large ids (wordStream ws)=
      (takePackedQueries large ids ws).map (fun (a,rest) => (a,wordStream rest)) := by
  induction ids generalizing ws with
  | nil => rfl
  | cons i ids ih =>
    simp only [takeQueries,takePackedQueries,take_packed_query_exact]
    cases e : takePackedQuery large i ws with
    | none => rfl
    | some x =>
      rcases x with ⟨p,tail⟩
      try simp only [Option.map_some]
      rw [ih]
      cases takePackedQueries large ids tail <;> rfl

def parsePacked {w : Nat} (large : 12<2^w) (ws : List (Word w)) : Option (CertificateImage w) :=
  match (takeBlock 16 ws).value with
  | none => none
  | some (front,tail) =>
    match outputOfFields front with
    | none => none
    | some out =>
      if OutputOK large out then
        match takePackedQueries large (List.finRange 10) tail with
        | some (xs,[]) => some ⟨out,xs⟩
        | _ => none
      else none

theorem parse_packed_exact {w : Nat} (large : 12<2^w) (ws : List (Word w)) :
    parsePacked large ws=parse large (wordStream ws) := by
  have pos : 0<w := by cases w <;> simp_all
  simp only [parsePacked,parse,take_block_exact pos]
  cases e : (takeBlock 16 ws).value with
  | none => rfl
  | some x =>
    rcases x with ⟨front,tail⟩
    try simp only [Option.map_some]
    cases h : outputOfFields front with
    | none => rfl
    | some p =>
      try simp only [Option.map_some]
      split
      · simp only [take_packed_queries_exact]
        cases r : takePackedQueries large (List.finRange 10) tail with
        | none => rfl
        | some x =>
          rcases x with ⟨img,rest⟩
          cases rest with
          | nil => rfl
          | cons hd tl =>
            have nonempty : wordStream (hd::tl)≠[] := by
              intro nil
              have len := word_stream_length (hd::tl)
              rw [nil] at len
              have product := Nat.mul_pos (show 0<(hd::tl).length by simp) pos
              change 0=(hd::tl).length*w at len
              omega
            change none = (match some (img,wordStream (hd::tl)) with
              | some (xs,[]) => some (CertificateImage.mk p xs)
              | _ => none)
            cases f : wordStream (hd::tl) with
            | nil => exact False.elim (nonempty f)
            | cons a as => rfl
      · rfl

def verifyPacked (I : Instance) (b : Nat) (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) : Bool :=
  let large := widened_large (global_large I b)
  match parsePacked large ws with
  | none => false
  | some image =>
    match gatherScores I b fit (List.finRange 10) image.queries with
    | none => false
    | some scores => checkOutput large (getScore scores) image.output

theorem verify_packed_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) :
    verifyPacked I b fit ws=verify I b fit (wordStream ws) := by
  simp only [verifyPacked,verify,parse_packed_exact]
  rfl

def verifyPackedBuffer (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b+1)) (buf : Buffer (globalWidth I b+1)) : Bool :=
  match (readBuffer H buf).value with
  | none => false
  | some ws => verifyPacked I b fit ws

theorem verify_packed_buffer_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b+1)) (buf : Buffer (globalWidth I b+1)) :
    verifyPackedBuffer I b fit H buf=verifyBuffer I b fit H buf := by
  unfold verifyPackedBuffer verifyBuffer
  cases (readBuffer H buf).value with
  | none => rfl
  | some ws => exact verify_packed_exact I b fit ws

theorem emitted_packed_certificate_accepted (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := emit I b fit
    verifyPackedBuffer I b fit out.buffer.heap out.buffer.value=true := by
  dsimp only
  rw [verify_packed_buffer_exact]
  exact emitted_certificate_accepted I b fit

theorem decoded_ref_width {w n d : Nat} (p : RefPacket w) (key : Witness.Ref n)
    (ok : decodeRef n d p=some key) : RefFits w key ∧ InStages d key := by
  unfold decodeRef at ok
  split at ok
  · rename_i i j e₁ e₂
    split at ok
    · split at ok
      · rename_i lt
        cases ok
        exact ⟨p.stage.isLt,lt⟩
      · contradiction
    · split at ok
      · split at ok
        · cases ok
          exact ⟨trivial,trivial⟩
        · split at ok
          · cases ok
            exact ⟨trivial,trivial⟩
          · contradiction
      · contradiction
  · contradiction

theorem decoded_instruction_width {w n d : Nat} (large : 12<2^w) (p : SlotPacket w)
    (e : Witness.Instruction (Witness.Ref n))
    (ok : decodeInstruction large d p=some e) :
    InstructionFits w e ∧ InstructionStages d e := by
  unfold decodeInstruction at ok
  split at ok
  · split at ok
    · cases ok
      exact ⟨trivial,trivial⟩
    · contradiction
  · split at ok
    · split at ok
      · cases h : parseCode large p.code with
        | none => simp [h] at ok
        | some c =>
          have eq : Witness.Instruction.edge c=e := by simpa only [h,Option.map_some,Option.some.injEq] using ok
          subst e
          exact ⟨(parse_code_canonical large p.code c h).choose,trivial⟩
      · contradiction
    · split at ok
      · split at ok
        · cases ha : decodeRef n d p.left with
          | none => simp [ha] at ok
          | some a =>
            cases hb : decodeRef n d p.right with
            | none => simp [ha,hb] at ok
            | some b =>
              have eq : Witness.Instruction.join a b=e := by
                rw [ha,hb] at ok
                exact Option.some.inj ok
              subst e
              have la := decoded_ref_width p.left a ha
              have lb := decoded_ref_width p.right b hb
              exact ⟨⟨la.1,lb.1⟩,⟨la.2,lb.2⟩⟩
        · contradiction
      · contradiction

theorem decoded_node_width {w n d : Nat} (large : 12<2^w) (p : SlotPacket w)
    (x : Witness.Node n (Witness.Ref n)) (ok : decodeSlot large n d p=some (some x)) :
    NodeFits w x ∧ InstructionStages d x.instruction := by
  unfold decodeSlot at ok
  split at ok
  · split at ok
    · cases Option.some.inj ok
    · cases ok
  · cases i : WitnessIntegration.checkedIndex n p.start.val with
    | none => simp [i] at ok
    | some i' =>
      cases j : WitnessIntegration.checkedIndex n p.finish.val with
      | none => simp [i,j] at ok
      | some j' =>
        cases g : parseGain large p.gain with
        | none => simp [i,j,g] at ok
        | some z =>
          cases e : decodeInstruction (n:=n) large d p with
          | none => simp [i,j,g,e] at ok
          | some f =>
            have eq : (⟨i',j',p.count.val,z,f⟩ : Witness.Node n (Witness.Ref n))=x := by
              rw [i,j,g,e] at ok
              exact Option.some.inj (Option.some.inj ok)
            subst x
            have width := decoded_instruction_width large p f e
            exact ⟨⟨p.count.isLt,(parse_gain_canonical large p.gain z g).choose,width.1⟩,width.2⟩

def scoreWork (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) : BitWork Tropical.Weight :=
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := StoredPreparation.prepare I b fit c true neg
  let ready := StoredPreparation.prepare_rep I b fit c true neg
  let out := PowerStore.numericalPrepared I b fit prep.heap prep.value c neg ready (by
    rw [RankedStore.loaded_count I b prep.heap prep.value c neg ready,
      PowerStore.loaded_budget_value I b prep.heap prep.value c neg ready]
    exact Nat.lt_of_le_of_lt (PowerStore.total_nodes_bound I b fit c neg (Weighted.budget I.params c)
      (Total.budget_le_quota I.params c)) (PowerStore.total_address_capacity I b))
  ⟨out.value,prep.bitOperations+out.bitOperations+8*fee (globalWidth I b)⟩

theorem score_work_value (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    (scoreWork I b fit id).value=scoreAt I b fit id := rfl

attribute [local irreducible] PowerStore.actualNumerical StoredPreparation.prepare fee
set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem score_work_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    (scoreWork I b fit id).bitOperations≤90000000000000000*WitnessFinish.budgetFactor I b := by
  let A := Weighted.N I+1
  let k := Total.ceilLog2 (I.params.K+1)
  let L := combinedWidth I b
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  have prep := StoredPreparation.prepare_cost I b fit c true neg
  have numeric := PowerStore.actual_numerical_input_cost I b fit c neg
  have scalar := Nat.mul_le_mul_left 8 (global_fee_linear I b)
  have kp : 1≤k := PowerStore.quota_depth_positive I
  have up : A^5≤A^6 := Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide)
  have first : A^5≤A^6*k := by
    have h := Nat.mul_le_mul_left (A^6) kp
    simpa only [Nat.mul_one] using Nat.le_trans (show A^5≤A^6*1 by rw [Nat.mul_one]; exact up) h
  have prepTerm := Nat.mul_le_mul_left 60000000000000000 (Nat.mul_le_mul_right (L^2) first)
  have nonzero := Nat.mul_le_mul (Nat.one_le_pow 6 A (by dsimp only [A]; omega)) kp
  have extra := Nat.mul_le_mul_left 10000000000000000 (Nat.mul_le_mul_right (L^2) nonzero)
  dsimp only [scoreWork,WitnessFinish.budgetFactor]
  change _≤90000000000000000*(A^6*k*L^2)
  change (StoredPreparation.prepare I b fit c true neg).bitOperations≤60000000000000000*A^5*L^2 at prep
  change (PowerStore.actualNumerical I b fit c neg).bitOperations≤20000000000000000*A^6*k*L^2 at numeric
  rw [PowerStore.actualNumerical.eq_def] at numeric
  dsimp only at numeric
  rw [←Nat.mul_assoc,show (8*16000000:Nat)=128000000 by decide] at scalar
  change 8*fee (globalWidth I b)≤128000000*L^2 at scalar
  dsimp only [c,neg] at prep numeric
  simp only [Nat.mul_assoc,Nat.one_mul] at prep numeric prepTerm extra ⊢
  omega

end Ohlc.WitnessCertificate

