import Ohlc.EagerGuardBounds

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

theorem origin_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (e : Code) (fields : CodeFields I e) :
    (originBits I C e).bitOperations≤1000*(wordBudget I b)^2 := by
  have code := generated_code_size I b fit e fields
  have size : vertexSize (originBits I C e).value≤6*wordBudget I b+8 := by
    rw [origin_bits_value,origin_value]
    exact vertex_size_bound I b _ (source_bound I b fit e fields)
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  dsimp only [originBits,codeRead] at size ⊢
  omega

theorem increment_bits_bound (I : Instance) (b i : Nat) (hi : i≤N I+1) :
    (indexAddBits i 1).bitOperations≤72*(wordBudget I b)^2 :=
  school_linear_bound _ _ _ (word_facts I b).2.1 (bounded_index_width I b i hi)
    (by rw [natural_one_width]; exact (word_facts I b).2.1)

theorem dest_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (e : Code) (fields : CodeFields I e) :
    (destBits I C e).bitOperations≤100000*(N I+1)*(wordBudget I b)^2 := by
  have code := generated_code_size I b fit e fields
  have size : vertexSize (destBits I C e).value≤6*wordBudget I b+8 := by
    rw [dest_bits_value,destination_value]
    exact vertex_size_bound I b _ (target_bound I b fit e fields)
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  cases e with
  | noStop i l =>
    have li := retained_bound I b fit l fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have bc := bar_bits_catalogue I b fit C i
    have idx := increment_bits_bound I b i ix
    cases l with
    | waiting =>
      have test := direct_comparison_cost I b .lt _ _ bc.2.1 (params_bound I b fit).1
      have width := width_from_magnitude I b _ bc.2.1
      dsimp only [destBits,codeRead,liveSize,intFieldBits] at size ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
      omega
    | active h =>
      have peak := maximum_expr_cost I b h _ li bc.2.1
      have width : intWidth (exprBits (addressWidth I) (.bin .high (.lit h) (.lit (barBits I C i).value.H))).value≤wordBudget I b := by
        rw [expr_bits_value]
        exact width_from_magnitude I b _ (max_abs_bound _ _ _ li bc.2.1)
      dsimp only [destBits,codeRead,liveSize,intFieldBits] at size ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
      omega
  | firstLoss i l f =>
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have test := (auxiliary_costs I b fit _ (bar_bits_catalogue I b fit C i) l f pf false).1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    omega
  | repeatLoss i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit C i ix
    have test := (auxiliary_costs I b fit _ (bar_bits_catalogue I b fit C i) .waiting f pf z).2.2.2
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    omega
  | firstDisable i l f =>
    have pf := critical_magnitude I b fit f fields.2.2
    have test := (auxiliary_costs I b fit I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) l f pf false).2.1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | repeatDisable i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have test := (auxiliary_costs I b fit I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) .waiting f pf z).2.1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | finishWaiting i =>
    have idx := increment_bits_bound I b i (by change i<N I at fields; omega)
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | finishActive i z h =>
    have idx := increment_bits_bound I b i (by have hi := fields.1; omega)
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | marking l | padding t =>
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

theorem gain_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (e : Code) (fields : CodeFields I e) :
    (gainBits I C e).bitOperations≤10000*(N I+1)*(wordBudget I b)^2 := by
  have code := generated_code_size I b fit e fields
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  have other := gain_expr_cost I b fit e fields 0 (by simp)
  cases e with
  | marking l =>
    have lookup := boundary_bits_bound I b fit C C.size (by rw [C.size_eq]; omega)
    have term := gain_expr_cost I b fit (.marking l) fields _ (boundary_bits_catalogue I b fit C C.size)
    dsimp only [gainBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lookup ⊢
    omega
  | _ =>
    dsimp only [gainBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega

theorem resource_width (I : Instance) (b : Nat) (e : Code) : natWidth (resource e)≤wordBudget I b := by
  have one := (word_facts I b).2.1
  have small : resource e≤1 := by cases e <;> simp only [resource] <;> omega
  exact Nat.le_trans (nat_width_mono small) (by rw [natural_one_width]; exact one)

theorem resource_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e) :
    (resourceBits (addressWidth I) e).bitOperations≤1000*(wordBudget I b)^2 := by
  have code := generated_code_size I b fit e fields
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  have rw := resource_width I b e
  dsimp only [resourceBits,codeRead,natFieldBits]
  omega

theorem padding_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e) (t : Terminal) :
    (paddingBits (addressWidth I) e t).bitOperations≤1000*(wordBudget I b)^2 := by
  have code := generated_code_size I b fit e fields
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  dsimp only [paddingBits,codeRead]
  omega

end EagerBit
end Ohlc
