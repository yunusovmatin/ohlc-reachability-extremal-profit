import ParserRepair.Block
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical

/-- Consume only the validated extent. A successful scan retains packed
    records for the existing continuation. The decoded node is discarded
    before the next recursive call and no decoded list is constructed. -/
def scanSlots {w : Nat} (a : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (n d : Nat) :
    (k base : Nat) → base+22*k≤a.size → BitWork (Option (List (SlotPacket w)))
  | 0,_,_ => ⟨some [],16*fee (parserWidth w)⟩
  | k+1,base,h =>
    let block := readBlock a 22 base (by omega)
    let overhead := block.bitOperations+2048*fee (parserWidth w)
    match slotOfFields block.value with
    | none => ⟨none,overhead⟩
    | some p =>
      if (decodeBound large cap eq n d p).isSome then
        let tail := scanSlots a large cap eq n d k (base+22) (by omega)
        ⟨tail.value.map (p::·),overhead+tail.bitOperations⟩
      else ⟨none,overhead⟩

def validSlots {w : Nat} (large : 12<2^w) (n d : Nat)
    (p : Option (List (SlotPacket w) × List (Word w))) :
    Option (List (SlotPacket w)) :=
  p.bind (fun (slots,_) => if (decodeCells large n d slots).isSome then some slots else none)

theorem cells_cons_isSome {w : Nat} (large : 12<2^w) (n d : Nat)
    (p : SlotPacket w) (ps : List (SlotPacket w)) :
    (decodeCells large n d (p::ps)).isSome =
      ((decodeSlot large n d p).isSome && (decodeCells large n d ps).isSome) := by
  simp only [decodeCells]
  cases decodeSlot large n d p <;> cases decodeCells large n d ps <;> rfl

theorem scan_slots_value {w : Nat} (a : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d k base : Nat) (backed : base+22*k≤a.size) :
    (scanSlots a large cap eq n d k base backed).value=
      validSlots large n d (takePackedSlots k (a.toList.drop base)) := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [scanSlots,takePackedSlots,read_block_at a 22 base (by omega)]
    cases hs : slotOfFields (readBlock a 22 base (by omega)).value with
    | none => rfl
    | some p =>
      simp only [decode_bound_exact,ih]
      cases e : takePackedSlots k (a.toList.drop (base+22)) with
      | none => cases decodeSlot large n d p <;> rfl
      | some tail =>
        obtain ⟨ps,rest⟩ := tail
        simp only [validSlots,Option.map_some,Option.bind_some,cells_cons_isSome]
        cases decodeSlot large n d p <;> cases decodeCells large n d ps <;> rfl

theorem scan_slots_cost {w : Nat} (a : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d k base : Nat) (backed : base+22*k≤a.size) :
    (scanSlots a large cap eq n d k base backed).bitOperations≤
      (2434*k+16)*fee (parserWidth w) := by
  induction k generalizing base with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have block := read_block_cost a 22 base (by omega)
    have tail := ih (base+22) (by omega)
    rw [scanSlots]
    dsimp only
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at block tail ⊢
    split
    · dsimp only; omega
    · split <;> dsimp only <;> omega

theorem slot_suffix {w : Nat} (a : Array (Word w)) (k base : Nat)
    (ps : List (SlotPacket w)) (rest : List (Word w))
    (ok : takePackedSlots k (a.toList.drop base)=some (ps,rest)) :
    rest=a.toList.drop (base+22*k) := by
  have h : (a.toList.drop base).drop (22*k)=rest := by
    induction k generalizing base ps rest with
    | zero =>
      exact congrArg Prod.snd (Option.some.inj ok)
    | succ k ih =>
      rw [takePackedSlots] at ok
      cases b : (takeBlock 22 (a.toList.drop base)).value with
      | none => simp [b] at ok
      | some pair =>
        obtain ⟨front,tail⟩ := pair
        rw [b] at ok
        dsimp only at ok
        cases s : slotOfFields front with
        | none => simp [s] at ok
        | some p =>
          rw [s] at ok
          cases next : takePackedSlots k tail with
          | none => simp [next] at ok
          | some pair =>
            obtain ⟨qs,suffix⟩ := pair
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa only [next,Option.map_some] using ok))
            obtain ⟨len,eq⟩ := take_block_split 22 _ front tail b
            have tailEq : tail=a.toList.drop (base+22) := by
              rw [←List.drop_drop,eq,←len]; simp
            have found := ih (base+22) qs suffix (by simpa only [tailEq] using next)
            rw [List.drop_drop] at found
            rw [List.drop_drop]
            rw [show base+22*(k+1)=base+22+22*k by omega]
            exact found
  rw [List.drop_drop] at h
  exact h.symm

end Ohlc.ParserRepair



