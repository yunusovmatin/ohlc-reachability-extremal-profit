import Ohlc.StoredEagerRecordCosts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem evaluate_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (c : Component) (pad : Bool) (e : Code) (fields : CodeFields I e) :
    (evaluateBits I H (global_large I b) ctx rep c pad e).bitOperations≤1000000*(N I+1)*fee (globalWidth I b) := by
  have sourceBound : VertexBound (N I) (2^b) (originBits I H (global_large I b) ctx rep e).value := by
    rw [origin_semantics]; exact source_bound I b fit e fields
  have targetBound : VertexBound (N I) (2^b) (destBits I H (global_large I b) ctx rep e).value := by
    rw [dest_semantics]; exact target_bound I b fit e fields
  have u := origin_bits_bound I b fit H ctx rep e fields
  have v := dest_bits_bound I b fit H ctx rep e fields
  have g := guard_bits_bound I b fit H ctx rep e fields
  have sourceValid := valid_bits_bound I b fit H ctx rep _ sourceBound
  have targetValid := valid_bits_bound I b fit H ctx rep _ targetBound
  have sourceSize := vertex_size_global I b _ sourceBound
  have targetSize := vertex_size_global I b _ targetBound
  have w := gain_bits_bound I b fit H ctx rep e fields
  have r := resource_bits_bound I b fit e fields
  have padding := padding_bits_bound I b fit e fields c.terminal
  have profitWidth : intWidth (gainBits I H (global_large I b) ctx rep e).value≤globalWidth I b := by
    rw [gain_semantics]
    exact Nat.le_trans (small_price_width _ b (generated_gain_bound I b fit e fields))
      (by have w:=(word_budget_global I b).2; omega)
  have resourceWidth := resource_width I b e
  have address := Nat.le_refl (globalWidth I b)
  have sq := fee_controls _ (global_width_positive I b)
  cases pad <;>
    dsimp only [evaluateBits,andBits,orBits,boolBits] <;>
    simp only [Bool.false_eq_true,Bool.true_eq,if_false,if_true,resourceBits,natFieldBits,intFieldBits,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at u v g sourceValid targetValid w r padding ⊢ <;>
    omega


end StoredEager
end Ohlc
