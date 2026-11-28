import Ohlc.CandidateProducer
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

theorem repeat_plan_fields (i f v : Nat) :
    (repeatPlan i f v).kind≤8 ∧ (repeatPlan i f v).candle=i ∧
    (repeatPlan i f v).liveSlot=0 ∧ (repeatPlan i f v).peakSlot=f := by
  unfold repeatPlan
  split <;> dsimp only <;> omega

theorem plan_fields_bounded (a : Layout) (j : Nat) :
    (plan a j).kind≤8 ∧ (plan a j).candle≤j ∧ (plan a j).liveSlot≤j ∧ (plan a j).peakSlot≤j := by
  have mod0:=Nat.mod_le j a.candle
  have div0:=Nat.div_le_self j a.candle
  have div1:=Nat.div_le_self (j%a.candle) a.inner
  have mod1:=Nat.mod_le (j%a.candle) a.inner
  have div2:=Nat.div_le_self ((j%a.candle%a.inner)-1) 2
  have div6:=Nat.div_le_self ((j%a.candle)-a.source) 6
  dsimp only [plan]
  split
  · split
    · split
      · dsimp only; omega
      · dsimp only; split <;> omega
    · split
      · have h:=repeat_plan_fields (j/a.candle) ((j%a.candle-a.source)/6) ((j%a.candle-a.source)%6)
        exact ⟨h.1,by rw [h.2.1]; exact div0,by rw [h.2.2.1]; omega,by rw [h.2.2.2]; omega⟩
      · dsimp only; omega
  · split <;> dsimp only <;> omega

theorem planned_operand_widths {q : Nat} (large : 12<2^q) (a : Layout) (j : Nat) (small : j<2^q) :
    (planBits q a j).value.kind<2^q ∧ (planBits q a j).value.candle<2^q ∧
    (planBits q a j).value.liveSlot<2^q ∧ (planBits q a j).value.peakSlot<2^q ∧
    natWidth j≤q ∧ natWidth (j-1)≤q := by
  rw [plan_bits_value]
  have b:=plan_fields_bounded a j
  have pos : 1≤q := by cases q with | zero=>simp at large | succ n=>omega
  exact ⟨by omega,by omega,by omega,by omega,nat_width_of_magnitude j q pos small,
    nat_width_of_magnitude (j-1) q pos (by omega)⟩

theorem price_at_fits {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int) (ptr : Word q)
    (rep : PricesRep H large ptr xs) (all : ∀x∈xs,Fits q (.finite x)) (j : Nat) :
    Fits q (.finite (priceAt H large xs.length ptr j).value) := by
  rw [price_at_value H large xs ptr rep]
  cases eq:xs[j]? with
  | none=>change 0<2^q; exact Nat.two_pow_pos _
  | some x=>exact all x (List.mem_of_getElem? eq)

end CandidateArena
end Ohlc
