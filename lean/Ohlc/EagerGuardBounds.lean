import Ohlc.EagerPrimitiveBounds

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

theorem valid_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (v : Vertex) (hv : VertexBound (N I) (2^b) v) :
    (validBits I C v).bitOperations≤50000*(N I+1)*(wordBudget I b)^2 := by
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  have size := vertex_size_bound I b v hv
  cases v with
  | boundary i l =>
    have price := boundary_bits_catalogue I b fit C i
    have lookup := boundary_bits_bound I b fit C i (by have hi := hv.1; omega)
    have live := live_guard_cost I b fit (boundaryBits I C i).value price l hv.2
    have ret := retained_bits_bound I b fit C l hv.2
    have idx := index_test_bound I b .le i C.size (by have hi := hv.1; omega) (by rw [C.size_eq]; omega)
    dsimp only [validBits,andBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lookup ret ⊢
    omega
  | postLoss i z =>
    have idx := index_test_bound I b .lt i C.size (by change i≤N I at hv; omega) (by rw [C.size_eq]; omega)
    dsimp only [validBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | terminal t =>
    dsimp only [validBits,boolBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

theorem guard_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (e : Code) (fields : CodeFields I e) :
    (guardBits I C e).bitOperations≤200000*(N I+1)*(wordBudget I b)^2 := by
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  have size := generated_code_size I b fit e fields
  have si : C.size≤N I+1 := by rw [C.size_eq]; omega
  have zero : (0:Int).natAbs≤2^b := by simp
  cases e with
  | noStop i l =>
    have li := retained_bound I b fit l fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have test := (local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) l li 0 zero false).1
    have ret := retained_bits_bound I b fit C l li
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret ⊢
    omega
  | firstLoss i l f =>
    have li := retained_bound I b fit l fields.2.1
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) l li f pf false
    have ret := retained_bits_bound I b fit C l li
    have mem := critical_scan_bound I b fit C f pf
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret mem ⊢
    omega
  | firstDisable i l f =>
    have li := retained_bound I b fit l fields.2.1
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) l li f pf false
    have ret := retained_bits_bound I b fit C l li
    have mem := critical_scan_bound I b fit C f pf
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret mem ⊢
    omega
  | repeatLoss i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) .waiting (by trivial) f pf z
    have mem := critical_scan_bound I b fit C f pf
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    omega
  | repeatDisable i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) .waiting (by trivial) f pf z
    have mem := critical_scan_bound I b fit C f pf
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    omega
  | finishWaiting i =>
    have ix : i≤N I+1 := by change i<N I at fields; omega
    have read := bar_bits_bound I b fit C i ix
    have cmp := direct_comparison_cost I b .lt _ _ (bar_bits_catalogue I b fit C i).2.2.2 (params_bound I b fit).1
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    omega
  | finishActive i z h =>
    have pf := critical_magnitude I b fit h fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit C i) .waiting (by trivial) h pf z
    have mem := critical_scan_bound I b fit C h pf
    have idx := index_test_bound I b .lt i C.size ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    omega
  | marking l =>
    have ret := retained_bits_bound I b fit C l (retained_bound I b fit l fields)
    dsimp only [guardBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at ret ⊢
    omega
  | padding t =>
    dsimp only [guardBits,boolBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

end EagerBit
end Ohlc
