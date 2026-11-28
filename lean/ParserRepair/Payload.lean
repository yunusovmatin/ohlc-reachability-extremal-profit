import ParserRepair.Syntax
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

/-- Materialise only packed continuation records after syntax succeeds.
    This pass reads the original allocation and performs no syntax decoding. -/
def packSlots {w : Nat} (a : Array (Word w)) :
    (k base : Nat) → base+22*k≤a.size → BitWork (Option (List (SlotPacket w)))
  | 0,_,_ => ⟨some [],16*fee (parserWidth w)⟩
  | k+1,base,h =>
    let block := readBlock a 22 base (by omega)
    let overhead := block.bitOperations+512*fee (parserWidth w)
    match slotOfFields block.value with
    | none => ⟨none,overhead⟩
    | some p =>
      let tail := packSlots a k (base+22) (by omega)
      ⟨tail.value.map (p::·),overhead+tail.bitOperations⟩

theorem pack_slots_exact {w : Nat} (a : Array (Word w)) (k base : Nat) (h : base+22*k≤a.size) :
    (packSlots a k base h).value=(takePackedSlots k (a.toList.drop base)).map Prod.fst := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [packSlots,takePackedSlots,read_block_at a 22 base (by omega)]
    cases slotOfFields (readBlock a 22 base (by omega)).value with
    | none => rfl
    | some p =>
      rw [ih]
      cases takePackedSlots k (a.toList.drop (base+22)) <;> rfl

theorem pack_slots_cost {w : Nat} (a : Array (Word w)) (k base : Nat) (h : base+22*k≤a.size) :
    (packSlots a k base h).bitOperations≤(1024*k+16)*fee (parserWidth w) := by
  induction k generalizing base with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have block := read_block_cost a 22 base (by omega)
    have tail := ih (base+22) (by omega)
    rw [packSlots]
    dsimp only
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at tail ⊢
    split <;> dsimp only <;> omega

end Ohlc.ParserRepair

