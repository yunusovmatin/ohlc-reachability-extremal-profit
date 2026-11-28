import Ohlc.StoredEagerSizes
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem valid_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (v : Vertex) (hv : VertexBound (N I) (2^b) v) :
    (validBits I H (global_large I b) ctx rep v).bitOperations≤50000*(N I+1)*fee (globalWidth I b) := by
  have countN : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  have size := vertex_size_global I b v hv
  cases v with
  | boundary i l =>
    have price := boundary_bits_catalogue I b fit H ctx rep i
    have lookup := boundary_bits_bound I b fit H ctx rep i (by have hi := hv.1; omega)
    have live := live_test_cost I b fit (boundary H (global_large I b) ctx i).value price l hv.2
    have ret := retained_bits_bound I b fit H ctx rep l hv.2
    have idx := index_test_bound I b .le i ctx.parameters.count (by have hi := hv.1; omega) (by rw [countN]; omega)
    dsimp only [validBits,andBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lookup ret ⊢
    simp only [parameters_value,countN] at *
    omega
  | postLoss i z =>
    have idx := index_test_bound I b .lt i ctx.parameters.count (by change i≤N I at hv; omega) (by rw [countN]; omega)
    dsimp only [validBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega
  | terminal t =>
    dsimp only [validBits,boolBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega

theorem guard_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (e : Code) (fields : CodeFields I e) :
    (guardBits I H (global_large I b) ctx rep e).bitOperations≤200000*(N I+1)*fee (globalWidth I b) := by
  have countN : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  have size := generated_code_size_global I b fit e fields
  have si : ctx.parameters.count≤N I+1 := by rw [countN]; omega
  have zero : (0:Int).natAbs≤2^b := by simp
  cases e with
  | noStop i l =>
    have li := retained_bound I b fit l fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have test := (local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) l li 0 zero false).1
    have ret := retained_bits_bound I b fit H ctx rep l li
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret ⊢
    simp only [parameters_value,countN] at *
    omega
  | firstLoss i l f =>
    have li := retained_bound I b fit l fields.2.1
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) l li f pf false
    have ret := retained_bits_bound I b fit H ctx rep l li
    have mem := critical_scan_bound I b fit H ctx rep f pf
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret mem ⊢
    simp only [parameters_value,countN] at *
    omega
  | firstDisable i l f =>
    have li := retained_bound I b fit l fields.2.1
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) l li f pf false
    have ret := retained_bits_bound I b fit H ctx rep l li
    have mem := critical_scan_bound I b fit H ctx rep f pf
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ret mem ⊢
    simp only [parameters_value,countN] at *
    omega
  | repeatLoss i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) .waiting (by trivial) f pf z
    have mem := critical_scan_bound I b fit H ctx rep f pf
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    simp only [parameters_value,countN] at *
    omega
  | repeatDisable i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) .waiting (by trivial) f pf z
    have mem := critical_scan_bound I b fit H ctx rep f pf
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    simp only [parameters_value,countN] at *
    omega
  | finishWaiting i =>
    have ix : i≤N I+1 := by change i<N I at fields; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have cmp := comparison_cost I b .lt _ _ (bar_bits_catalogue I b fit H ctx rep i).2.2.2 (params_bound I b fit).1
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    simp only [parameters_value,countN] at *
    omega
  | finishActive i z h =>
    have pf := critical_magnitude I b fit h fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have tests := local_guard_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) .waiting (by trivial) h pf z
    have mem := critical_scan_bound I b fit H ctx rep h pf
    have idx := index_test_bound I b .lt i ctx.parameters.count ix si
    dsimp only [guardBits,andBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read mem ⊢
    simp only [parameters_value,countN] at *
    omega
  | marking l =>
    have ret := retained_bits_bound I b fit H ctx rep l (retained_bound I b fit l fields)
    dsimp only [guardBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at ret ⊢
    simp only [parameters_value,countN] at *
    omega
  | padding t =>
    dsimp only [guardBits,boolBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega


end StoredEager
end Ohlc
