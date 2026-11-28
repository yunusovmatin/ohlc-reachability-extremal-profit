import RecordStore.Checks
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

structure WalkResult (q : Nat) where
  bank : Bank q 166
  used : Nat
  accepted : Bool
  headerWords : Nat
  slotVisits : Nat
  bitOperations : Nat

def walk {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w) :
    (ids : List (Fin 10)) → (start base : Nat) → start+ids.length≤10 →
    Bank (parserWidth w) 166 → WalkResult (parserWidth w)
  | [],start,base,_,bank =>
    ⟨bank,start,decide (x.size≤base),0,0,32*fee (parserWidth w)⟩
  | id::ids,start,base,bound,bank =>
    let q := parserWidth w
    let a := headerAt x cap id base
    match a.value with
    | none => ⟨bank,start,false,a.allocated,a.slotVisits,a.bitOperations+64*fee q⟩
    | some h =>
      let put := copyInto h.bank bank (16+15*start) (by simp only [List.length_cons] at bound; omega) 15 (by decide)
      let tail := walk x large cap ce ids (start+1) h.next (by simp only [List.length_cons] at bound;omega) put.value
      ⟨tail.bank,tail.used,tail.accepted,a.allocated+tail.headerWords,a.slotVisits+tail.slotVisits,
        a.bitOperations+put.bitOperations+tail.bitOperations+64*fee q⟩

theorem header_words_bound {w : Nat} (x : Array (Word w)) (cap : Nat)
    (id : Fin 10) (base : Nat) : (headerAt x cap id base).allocated≤17 := by
  unfold headerAt
  simp only [scan_tail_zero]
  split
  · split
    · split <;> exact Nat.le_refl _
    · exact Nat.le_refl _
  · exact Nat.zero_le _

theorem walk_counters {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (ids : List (Fin 10)) (start base : Nat) (bound : start+ids.length≤10) (dst : Bank (parserWidth w) 166) :
    let result := walk x large cap ce ids start base bound dst
    start≤result.used ∧ result.used≤start+ids.length ∧ result.headerWords≤17*ids.length ∧
    result.bank.heap.allocatedWords=dst.heap.allocatedWords ∧
    result.slotVisits≤ids.length*x.size ∧
    result.bitOperations≤((2434*x.size+778)*ids.length+32)*fee (parserWidth w) := by
  induction ids generalizing start base dst with
  | nil =>
    exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,rfl,Nat.zero_le _,Nat.le_refl _⟩
  | cons id ids ih =>
    dsimp only
    rw [walk]
    dsimp only
    have h := header_at_cost x large cap ce id base
    have slots := header_slot_visits x cap id base
    have words := header_words_bound x cap id base
    simp only [List.length_cons] at bound
    split
    · dsimp only
      refine ⟨Nat.le_refl _,by omega,by simp only [List.length_cons]; omega,rfl,by simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega,?_⟩
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at h ⊢
      omega
    · rename_i ready he
      let put := copyInto ready.bank dst (16+15*start) (by omega) 15 (by decide)
      obtain ⟨lo,hi,hw,sz,sv,cost⟩ := ih (start+1) ready.next (by omega) put.value
      have write := copy_into_cost ready.bank dst (16+15*start) (by omega) 15 (by decide)
      have mem := (copy_into_owner ready.bank dst (16+15*start) (by omega) 15 (by decide)).2.2
      change put.bitOperations=214*fee (parserWidth w) at write
      change put.value.heap.allocatedWords=dst.heap.allocatedWords at mem
      let r := walk x large cap ce ids (start+1) ready.next (by omega) put.value
      change start≤r.used ∧ r.used≤start+(id::ids).length ∧ _+(r.headerWords)≤17*(id::ids).length ∧ _
      change start+1≤r.used at lo
      change r.used≤start+1+ids.length at hi
      change r.headerWords≤17*ids.length at hw
      change r.slotVisits≤ids.length*x.size at sv
      refine ⟨by omega,by simp only [List.length_cons]; omega,by simp only [List.length_cons]; omega,
        sz.trans mem,?_,?_⟩
      · change (headerAt x cap id base).slotVisits+r.slotVisits≤_
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega
      · change (headerAt x cap id base).bitOperations+put.bitOperations+r.bitOperations+64*fee (parserWidth w)≤_
        change r.bitOperations≤_ at cost
        simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul] at h cost ⊢
        omega

theorem walk_preserves_prefix {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (ids : List (Fin 10)) (start base : Nat) (bound : start+ids.length≤10)
    (dst : Bank (parserWidth w) 166) (i : Fin 166) (before : i.val<16+15*start) :
    (raw (walk x large cap ce ids start base bound dst).bank i).value=(raw dst i).value := by
  induction ids generalizing start base dst with
  | nil => rfl
  | cons id ids ih =>
    simp only [List.length_cons] at bound
    rw [walk]
    dsimp only
    split
    · rfl
    · rename_i ready he
      let put := copyInto ready.bank dst (16+15*start) (by omega) 15 (by decide)
      change (raw (walk x large cap ce ids (start+1) ready.next (by omega) put.value).bank i).value=_
      rw [ih (start+1) ready.next (by omega) put.value (by omega)]
      unfold put
      rw [copy_into_values,dif_neg (by omega)]

def HeaderWords {w q : Nat} (dst : Bank q 166) : Nat → List (QueryHeader w) → Prop
  | _,[] => True
  | start,h::hs => (∀ j : Fin 15, ∀ i : Fin 166, i.val=16+15*start+j.val →
      (raw dst i).value.val=((headerFields h)[j.val]'(by rw [header_fields_length];exact j.isLt)).val) ∧
      HeaderWords dst (start+1) hs

theorem header_packet_word {w : Nat} (g : Fin 15 → Word w) (j : Fin 15) :
    (headerFields (headerPacket g))[j.val]'(by rw [header_fields_length];exact j.isLt)=g j := by
  have e : headerFields (headerPacket g)=List.ofFn g := by
    rfl
  simp only [e,List.getElem_ofFn]

theorem walk_exact {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (ids : List (Fin 10)) (start base : Nat) (bound : start+ids.length≤10)
    (dst : Bank (parserWidth w) 166) :
    let r := walk x large cap ce ids start base bound dst
    r.accepted=(checkQueriesAt x large cap ce ids base).value.isSome ∧
    ∀ hs, (checkQueriesAt x large cap ce ids base).value=some hs →
      r.used=start+ids.length ∧ HeaderWords r.bank start hs := by
  induction ids generalizing start base dst with
  | nil =>
    dsimp only [walk,checkQueriesAt]
    by_cases e : x.size≤base
    · simp only [if_pos e,decide_eq_true_eq,e,if_true,decide_true,Option.isSome_some,true_and,Option.some.injEq,List.length_nil,Nat.add_zero]
      intro hs same
      subst hs
      exact trivial
    · simp only [if_neg e,decide_eq_false_iff_not.mpr e,Option.isSome_none,true_and]
      intro hs bad; cases bad
  | cons id ids ih =>
    simp only [List.length_cons] at bound
    rw [walk,checkQueriesAt]
    dsimp only
    have ref := header_at_refines x large cap ce id base
    cases e : (checkQueryAt x large cap ce id base).value with
    | none =>
      rw [e] at ref
      have no : (headerAt x cap id base).value=none := by
        cases a : (headerAt x cap id base).value with
        | none => rfl
        | some p => rw [a] at ref; cases ref.1
      rw [no]
      refine ⟨rfl,?_⟩
      intro hs bad; cases bad
    | some hd =>
      obtain ⟨room,found,head⟩ := ref.2 hd e
      rw [found]
      let put := copyInto (bankOf x 15 base room (by decide)).value dst (16+15*start) (by omega) 15 (by decide)
      let r := walk x large cap ce ids (start+1) (advance base hd) (by omega) put.value
      have v := ih (start+1) (advance base hd) (by omega) put.value
      dsimp only at v
      have accepted : r.accepted=(checkQueriesAt x large cap ce ids (advance base hd)).value.isSome := v.1
      refine ⟨accepted.trans Option.isSome_map.symm,?_⟩
      intro hs h
      have option : (checkQueriesAt x large cap ce ids (advance base hd)).value.map (hd::·)=some hs := h
      cases tail : (checkQueriesAt x large cap ce ids (advance base hd)).value with
      | none => rw [tail] at option; cases option
      | some rest =>
        rw [tail] at option
        have eq : hd::rest=hs := Option.some.inj option
        subst hs
        obtain ⟨used,stored⟩ := v.2 rest tail
        change r.used=start+(id::ids).length ∧ HeaderWords r.bank start (hd::rest)
        change r.used=start+1+ids.length at used
        refine ⟨by simp only [List.length_cons]; omega,?_,stored⟩
        intro j i pos
        have ji := j.isLt
        have before : i.val<16+15*(start+1) := by omega
        have p := walk_preserves_prefix x large cap ce ids (start+1) (advance base hd) (by omega) put.value i before
        change (raw r.bank i).value.val=_
        rw [p]
        unfold put
        rw [copy_into_values,dif_pos (by omega)]
        have jiEq : (⟨i.val-(16+15*start),by omega⟩ : Fin 15)=j := Fin.ext (by dsimp only; omega)
        rw [jiEq,bank_word,head,header_packet_word]
        rfl

end Ohlc.RecordStore








