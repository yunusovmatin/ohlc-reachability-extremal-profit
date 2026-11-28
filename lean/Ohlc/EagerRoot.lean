import Ohlc.EagerRecordBounds

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

theorem evaluate_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (fields : CodeFields I e) :
    (evaluateBits I C c pad e).bitOperations≤1000000*(N I+1)*(wordBudget I b)^2 := by
  have sourceBound : VertexBound (N I) (2^b) (originBits I C e).value := by
    rw [origin_bits_value,origin_value]; exact source_bound I b fit e fields
  have targetBound : VertexBound (N I) (2^b) (destBits I C e).value := by
    rw [dest_bits_value,destination_value]; exact target_bound I b fit e fields
  have u := origin_bits_bound I b fit C e fields
  have v := dest_bits_bound I b fit C e fields
  have g := guard_bits_bound I b fit C e fields
  have sourceValid := valid_bits_bound I b fit C _ sourceBound
  have targetValid := valid_bits_bound I b fit C _ targetBound
  have sourceSize := vertex_size_bound I b _ sourceBound
  have targetSize := vertex_size_bound I b _ targetBound
  have w := gain_bits_bound I b fit C e fields
  have r := resource_bits_bound I b fit e fields
  have padding := padding_bits_bound I b fit e fields c.terminal
  have profitWidth : intWidth (gainBits I C e).value≤wordBudget I b := by
    rw [gain_bits_value,gain_value]
    exact Nat.le_trans (small_price_width _ b (generated_gain_bound I b fit e fields))
      (by dsimp only [wordBudget]; omega)
  have resourceWidth := resource_width I b e
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  cases pad <;>
    dsimp only [evaluateBits,andBits,orBits,boolBits] <;>
    simp only [Bool.false_eq_true,Bool.true_eq,if_false,if_true,resourceBits,natFieldBits,intFieldBits,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at u v g sourceValid targetValid w r padding ⊢ <;>
    omega

theorem generated_checker_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    (evaluateBits I C c pad e).bitOperations≤400000000*(N I+1)*(combinedWidth I b)^2 := by
  have result := evaluate_bits_bound I b fit C c pad e (measured_candidate_fields I C c e mem)
  have square := Nat.pow_le_pow_left (word_budget_linear I b fit) 2
  rw [Nat.mul_pow] at square
  have scaled := Nat.mul_le_mul_left (1000000*(N I+1)) square
  have eq : (1000000*(N I+1))*((20^2)*(combinedWidth I b)^2)=
      400000000*(N I+1)*(combinedWidth I b)^2 := by
    simp only [Nat.reducePow]
    rw [←Nat.mul_assoc,Nat.mul_right_comm 1000000 (N I+1) 400]
  rw [eq] at scaled
  exact Nat.le_trans result scaled

/-- Closed candidate-sensitive root: no legality or output-bound premise. -/
theorem eager_checker_root (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    (evaluateBits I C c pad e).value=(evaluateEdge I C c pad e).value ∧
    ((evaluateBits I C c pad e).value.allowed=true ↔ Bridge.Legal I c pad e) ∧
    (evaluateBits I C c pad e).bitOperations≤400000000*(N I+1)*(combinedWidth I b)^2 :=
  ⟨evaluate_bits_value I C c pad e,evaluate_bits_legal I C c pad e,
    generated_checker_bit_bound I b fit C c pad e mem⟩

end EagerBit
end Ohlc
