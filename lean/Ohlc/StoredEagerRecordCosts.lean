import Ohlc.StoredEagerGuardCosts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem gain_expr_cost (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e)
    (p : Int) (hp : p.natAbs≤2^b) :
    (exprBits (globalWidth I b) (gainExpr I.params p e)).bitOperations≤1000*fee (globalWidth I b) := by
  have cat:=gain_expr_catalogue I b fit e fields p hp
  have bound:=expr_bits_bound (globalWidth I b) (globalWidth I b) (Nat.le_refl _) (global_width_positive I b)
    (gainExpr I.params p e) (fun x hx=>Nat.le_trans (radius_width b _ cat.1 x hx) (word_budget_global I b).2)
  have scale:=Nat.mul_le_mul_right ((globalWidth I b)^2) (Nat.mul_le_mul_left 200 cat.2)
  have fees:=Nat.mul_le_mul_left 1000 (fee_controls _ (global_width_positive I b)).1
  exact Nat.le_trans bound (Nat.le_trans scale fees)

theorem origin_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (e : Code) (fields : CodeFields I e) :
    (originBits I H (global_large I b) ctx rep e).bitOperations≤1000*fee (globalWidth I b) := by
  have countN : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have code := generated_code_size_global I b fit e fields
  have size : vertexSize (originBits I H (global_large I b) ctx rep e).value≤6*globalWidth I b+8 := by
    rw [origin_semantics]
    exact vertex_size_global I b _ (source_bound I b fit e fields)
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  dsimp only [originBits,codeRead] at size ⊢
  simp only [parameters_value,countN] at *
  omega

theorem dest_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (e : Code) (fields : CodeFields I e) :
    (destBits I H (global_large I b) ctx rep e).bitOperations≤100000*(N I+1)*fee (globalWidth I b) := by
  have countN : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have code := generated_code_size_global I b fit e fields
  have size : vertexSize (destBits I H (global_large I b) ctx rep e).value≤6*globalWidth I b+8 := by
    rw [dest_semantics]
    exact vertex_size_global I b _ (target_bound I b fit e fields)
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  cases e with
  | noStop i l =>
    have li := retained_bound I b fit l fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have bc := bar_bits_catalogue I b fit H ctx rep i
    have idx := increment_bits_bound I b i ix
    cases l with
    | waiting =>
      have test := comparison_cost I b .lt _ _ bc.2.1 (params_bound I b fit).1
      have width := width_global I b _ bc.2.1
      dsimp only [destBits,codeRead,liveSize,intFieldBits] at size ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
      simp only [parameters_value,countN] at *
      omega
    | active h =>
      have peak := maximum_expr_cost I b h _ li bc.2.1
      have width : intWidth (exprBits (globalWidth I b) (.bin .high (.lit h) (.lit (readCandle I H (global_large I b) ctx rep i).value.H))).value≤globalWidth I b := by
        rw [expr_bits_value]
        exact width_global I b _ (max_abs_bound _ _ _ li bc.2.1)
      dsimp only [destBits,codeRead,liveSize,intFieldBits] at size ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
      simp only [parameters_value,countN] at *
      omega
  | firstLoss i l f =>
    have pf := critical_magnitude I b fit f fields.2.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have test := (auxiliary_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) l f pf false).1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    simp only [parameters_value,countN] at *
    omega
  | repeatLoss i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have ix : i≤N I+1 := by have hi := fields.1; omega
    have read := bar_bits_bound I b fit H ctx rep i ix
    have test := (auxiliary_costs I b fit _ (bar_bits_catalogue I b fit H ctx rep i) .waiting f pf z).2.2.2
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at read ⊢
    simp only [parameters_value,countN] at *
    omega
  | firstDisable i l f =>
    have pf := critical_magnitude I b fit f fields.2.2
    have test := (auxiliary_costs I b fit I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) l f pf false).2.1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega
  | repeatDisable i z f =>
    have pf := critical_magnitude I b fit f fields.2
    have test := (auxiliary_costs I b fit I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) .waiting f pf z).2.1
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega
  | finishWaiting i =>
    have idx := increment_bits_bound I b i (by change i<N I at fields; omega)
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega
  | finishActive i z h =>
    have idx := increment_bits_bound I b i (by have hi := fields.1; omega)
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega
  | marking l | padding t =>
    dsimp only [destBits,codeRead] at size ⊢
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega

theorem gain_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (e : Code) (fields : CodeFields I e) :
    (gainBits I H (global_large I b) ctx rep e).bitOperations≤10000*(N I+1)*fee (globalWidth I b) := by
  have countN : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have code := generated_code_size_global I b fit e fields
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  have other := gain_expr_cost I b fit e fields 0 (by simp)
  cases e with
  | marking l =>
    have lookup := boundary_bits_bound I b fit H ctx rep ctx.parameters.count (by rw [countN]; omega)
    have term := gain_expr_cost I b fit (.marking l) fields _ (boundary_bits_catalogue I b fit H ctx rep ctx.parameters.count)
    dsimp only [gainBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lookup ⊢
    simp only [parameters_value,countN] at *
    omega
  | _ =>
    dsimp only [gainBits,codeRead]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    simp only [parameters_value,countN] at *
    omega

theorem resource_width (I : Instance) (b : Nat) (e : Code) : natWidth (resource e)≤globalWidth I b := by
  have one := global_width_positive I b
  have small : resource e≤1 := by cases e <;> simp only [resource] <;> omega
  exact Nat.le_trans (nat_width_mono small) (by rw [natural_one_width]; exact one)

theorem resource_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e) :
    (resourceBits (globalWidth I b) e).bitOperations≤1000*fee (globalWidth I b) := by
  have code := generated_code_size_global I b fit e fields
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  have rw := resource_width I b e
  dsimp only [resourceBits,codeRead,natFieldBits]
  omega

theorem padding_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e) (t : Terminal) :
    (paddingBits (globalWidth I b) e t).bitOperations≤1000*fee (globalWidth I b) := by
  have code := generated_code_size_global I b fit e fields
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  dsimp only [paddingBits,codeRead]
  omega


end StoredEager
end Ohlc
