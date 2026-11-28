import GuardedVerifier.Read
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

/-- The parser's arithmetic width covers the product of three header
    fields, the record stride, and intermediate additions. -/
def parserWidth (w : Nat) : Nat := 3*w+10

theorem parser_fee_mono (w : Nat) : fee w≤fee (parserWidth w) := by
  have h : w+3≤parserWidth w+3 := by unfold parserWidth; omega
  exact Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left h 2)

theorem header_extent_width {w : Nat} (hdr : QueryHeader w) :
    22*((hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val))<2^parserWidth w := by
  have positive : 0<2^w := Nat.two_pow_pos _
  have da : hdr.dimension.val≤2^w := Nat.le_of_lt hdr.dimension.isLt
  have sa : hdr.stages.val+2≤3*2^w := by have h := hdr.stages.isLt; omega
  have b := Nat.mul_le_mul_left 22 (Nat.mul_le_mul sa (Nat.mul_le_mul da da))
  have eq : 22*(3*2^w*(2^w*2^w))=66*2^(3*w) := by
    rw [show 3*w=w+w+w by omega,Nat.pow_add,Nat.pow_add]
    rw [←show (22*3:Nat)=66 by decide]
    ac_rfl
  rw [eq] at b
  unfold parserWidth
  rw [Nat.pow_add]
  exact Nat.lt_of_le_of_lt b (by
    change 66*2^(3*w)<2^(3*w)*1024
    have p := Nat.two_pow_pos (3*w)
    rw [Nat.mul_comm (2^(3*w)) 1024]
    omega)

theorem slots_span {w : Nat} (k : Nat) (words rest : List (Word w))
    (slots : List (SlotPacket w)) (ok : takePackedSlots k words=some (slots,rest)) :
    slots.length=k ∧ words.length=22*k+rest.length := by
  induction k generalizing words rest slots with
  | zero =>
    change some ([],words)=some (slots,rest) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    simp
  | succ k ih =>
    rw [takePackedSlots] at ok
    cases h : (takeBlock 22 words).value with
    | none => simp [h] at ok
    | some f =>
      rcases f with ⟨front,tail⟩
      rw [h] at ok
      dsimp only at ok
      cases p : slotOfFields front with
      | none => simp [p] at ok
      | some node =>
        cases e : takePackedSlots k tail with
        | none => simp [p,e] at ok
        | some pair =>
          rcases pair with ⟨ns,remaining⟩
          simp only [p,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          obtain ⟨len,tailLen⟩ := ih tail remaining ns e
          obtain ⟨preLen,whole⟩ := take_block_split 22 words front tail h
          have wordLen := congrArg List.length whole
          rw [List.length_append,preLen,tailLen] at wordLen
          simp only [List.length_cons,len]
          exact ⟨trivial,by omega⟩

/-- The prior decoder scans the list until the first failure. Charge its
    full input length, including room for a decoded cell and a list link
    at each successful step and one length-count traversal. -/
def cellsSyntaxWork {w : Nat} (large : 12<2^w) (n d : Nat)
    (ps : List (SlotPacket w)) : BitWork Bool :=
  ⟨(decodeCells large n d ps).isSome,(512*ps.length+4)*fee (parserWidth w)⟩

theorem cells_syntax_value {w : Nat} (large : 12<2^w) (n d : Nat) (ps : List (SlotPacket w)) :
    (cellsSyntaxWork large n d ps).value=(decodeCells large n d ps).isSome := rfl

theorem cells_syntax_cost {w : Nat} (large : 12<2^w) (n d : Nat) (ps : List (SlotPacket w)) :
    (cellsSyntaxWork large n d ps).bitOperations≤(512*ps.length+4)*fee (parserWidth w) :=
  Nat.le_refl _

def queryWork {w : Nat} (large : 12<2^w) (id : Fin 10) (ws : List (Word w)) :
    BitWork (Option (QueryImage w × List (Word w))) :=
  let front := takeBlock 15 ws
  let fixed := front.bitOperations+1024*fee (parserWidth w)
  match front.value with
  | none => ⟨none,fixed⟩
  | some (pre,tail) =>
    match headerOfFields pre with
    | none => ⟨none,fixed⟩
    | some hdr =>
      if HeaderOK large id hdr then
        let k := (hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val)
        let len := wordLength tail
        let base := fixed+len.bitOperations
        if 22*k≤len.value then
          let cells := packedSlotsWork k tail
          match cells.value with
          | none => ⟨none,base+cells.bitOperations⟩
          | some (nodes,rest) =>
            let valid := cellsSyntaxWork large hdr.dimension.val hdr.stages.val nodes
            ⟨if valid.value then some (⟨hdr,nodes⟩,rest) else none,
              base+cells.bitOperations+valid.bitOperations⟩
        else ⟨none,base⟩
      else ⟨none,fixed⟩

attribute [local irreducible] takeBlock takePackedSlots packedSlotsWork cellsSyntaxWork decodeCells wordLength
set_option maxHeartbeats 350000 in
theorem query_work_value {w : Nat} (large : 12<2^w) (id : Fin 10) (ws : List (Word w)) :
    (queryWork large id ws).value=takePackedQuery large id ws := by
  simp only [queryWork,takePackedQuery]
  cases f : (takeBlock 15 ws).value with
  | none => rfl
  | some pair =>
    rcases pair with ⟨pre,tail⟩
    dsimp only
    cases h : headerOfFields pre with
    | none => rfl
    | some hdr =>
      dsimp only
      by_cases good : HeaderOK large id hdr
      · simp only [if_pos good,word_length_value]
        let k := (hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val)
        by_cases enough : 22*k≤tail.length
        · dsimp only [k] at enough
          simp only [if_pos enough,packed_slots_work_value]
          cases e : takePackedSlots k tail with
          | none => rfl
          | some p =>
            rcases p with ⟨nodes,rest⟩
            dsimp only
            rw [cells_syntax_value]
        · dsimp only [k] at enough
          rw [if_neg enough]
          cases e : takePackedSlots k tail with
          | none => rfl
          | some p =>
            rcases p with ⟨nodes,rest⟩
            obtain ⟨_,total⟩ := slots_span k tail rest nodes e
            exact False.elim (enough (by omega))
      · simp only [if_neg good]

end Ohlc.GuardedVerifier

