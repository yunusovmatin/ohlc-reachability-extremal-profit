import RecordStore.Root
set_option autoImplicit false
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

theorem register_primitive_fee (q a b : Nat) (aw : a≤q+1) (bw : b≤q+1) :
    school a b≤fee q := by
  unfold school fee
  have h := Nat.pow_le_pow_left (show a+b+1≤2*(q+3) by omega) 2
  have m := Nat.mul_le_mul_left 8 h
  rw [Nat.mul_pow,←Nat.mul_assoc] at m
  omega

theorem wire_register_primitives {w k : Nat} (x : Array (Word w)) (base : Nat)
    (room : base+k≤x.size) (small : k≤22) (i : Fin k) :
    let f := (field (bankOf x k base room small).value i).value
    natWidth f≤parserWidth w ∧ natWidth (f+1)≤parserWidth w ∧
    school (natWidth (f+1)) (natWidth (2^w))≤fee (parserWidth w) := by
  dsimp only
  let f := (field (bankOf x k base room small).value i).value
  let q := parserWidth w
  obtain ⟨raw,bump⟩ := read_register_width x base room small i
  have qpos : 1≤q := by unfold q parserWidth;omega
  have grow : w≤q := by unfold q parserWidth;omega
  have qcap : 2^w<2^q :=
    Nat.pow_lt_pow_right (by decide) (by unfold q parserWidth;omega)
  have field : natWidth f≤q := nat_width_of_magnitude _ _ qpos (by omega)
  have bumpW : natWidth (f+1)≤q := nat_width_of_magnitude _ _ qpos bump
  have capW : natWidth (2^w)≤q := nat_width_of_magnitude _ _ qpos qcap
  change natWidth f≤q ∧ natWidth (f+1)≤q ∧ school (natWidth (f+1)) (natWidth (2^w))≤fee q
  exact ⟨field,bumpW,register_primitive_fee q _ _ (by omega) (by omega)⟩

theorem temporary_slot_allocated {w : Nat} (x : External w) (valid : BoundaryOK x)
    (k base : Nat) (backed : base+22*k≤x.words.size) (s : Fin k) (i : Fin 22) :
    let address := base+22*s.val
    let b := (bankOf x.words 22 address (by have h:=s.isLt;omega) (by decide)).value
    b.heap.allocatedWords=24 ∧ b.ptr.val<b.heap.next ∧
    i.val+2<b.heap.allocatedWords ∧ address+i.val<x.words.size ∧ address+i.val<2^w := by
  dsimp only
  have z := s.isLt
  have v := i.isLt
  have room : base+22*s.val+22≤x.words.size := by omega
  have size := bank_storage x.words 22 (base+22*s.val) room (by decide)
  have loc := raw_address (bankOf x.words 22 (base+22*s.val) room (by decide)).value i
  have mem := block_address x valid 22 (base+22*s.val) room i
  exact ⟨size,loc.1,by omega,mem⟩

theorem rejected_slot_accounting {w : Nat} (x : Array (Word w)) (cap n d k base : Nat)
    (backed : base+22*(k+1)≤x.size)
    (no : (slotAt x cap n d base (by omega)).value=false) :
    let r := scanRecords x cap n d (k+1) base backed
    r.accepted=false ∧ r.visited=1 ∧ 24*fee (parserWidth w)≤r.bitOperations := by
  have paid := scan_pays_slot_allocations x cap n d (k+1) base backed
  simp only [scanRecords,no,Bool.false_eq_true,if_false] at paid ⊢
  exact ⟨trivial,trivial,paid⟩

end Ohlc.RecordStore



