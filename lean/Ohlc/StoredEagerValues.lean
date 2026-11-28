import Ohlc.StoredEagerCompute
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem count_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) : ctx.parameters.count=C.size := by
  rw [C.size_eq]; exact congrArg ParameterData.count rep.1

theorem critical_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (x : Int) :
    (member H large ctx.refs.criticalCount.val ctx.refs.critical x).value=(EagerBit.memberBits (addressWidth I) x C.critical).value := by
  rw [rep.2.2.2,C.critical_eq]; exact member_value H large I.critical ctx.refs.critical rep.2.2.1 x _

theorem retained_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (l : Live) :
    (retainedBits I H large ctx rep l).value=(EagerBit.retainedBits I C l).value := by
  cases l with
  | waiting=>rfl
  | active h=>exact critical_value I H large ctx rep C h

theorem valid_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (v : Vertex) :
    (validBits I H large ctx rep v).value=(EagerBit.validBits I C v).value := by
  cases v <;> simp only [validBits,EagerBit.validBits,andBits,boolBits,
    boundary_typed I H large ctx rep C,retained_value I H large ctx rep C,
    parameters_value,test_bits_value,count_value I H large ctx rep C]

theorem guard_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (e : Code) :
    (guardBits I H large ctx rep e).value=(EagerBit.guardBits I C e).value := by
  cases e <;> simp only [guardBits,EagerBit.guardBits,andBits,boolBits,
    candle_typed I H large ctx rep C,retained_value I H large ctx rep C,
    critical_value I H large ctx rep C,parameters_value,test_bits_value,count_value I H large ctx rep C]

theorem origin_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (e : Code) :
    (originBits I H large ctx rep e).value=(EagerBit.originBits I C e).value := by
  cases e <;> simp only [originBits,EagerBit.originBits,count_value I H large ctx rep C]

theorem dest_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (e : Code) :
    (destBits I H large ctx rep e).value=(EagerBit.destBits I C e).value := by
  cases e with
  | noStop i l=> cases l <;> simp only [destBits,EagerBit.destBits,
      candle_typed I H large ctx rep C,parameters_value,test_bits_value,expr_bits_value]
  | _=>simp only [destBits,EagerBit.destBits,candle_typed I H large ctx rep C,parameters_value,test_bits_value,expr_bits_value]

theorem gain_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (e : Code) :
    (gainBits I H large ctx rep e).value=(EagerBit.gainBits I C e).value := by
  cases e <;> simp only [gainBits,EagerBit.gainBits,parameters_value,
    boundary_typed I H large ctx rep C,count_value I H large ctx rep C,expr_bits_value]

theorem evaluate_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateBits I H large ctx rep c pad e).value=(EagerBit.evaluateBits I C c pad e).value := by
  cases pad <;> simp only [evaluateBits,EagerBit.evaluateBits,origin_value I H large ctx rep C,
    dest_value I H large ctx rep C,guard_value I H large ctx rep C,valid_value I H large ctx rep C,
    gain_value I H large ctx rep C,resourceBits,EagerBit.resourceBits,paddingBits,EagerBit.paddingBits,andBits,orBits,boolBits,Bool.false_eq_true,Bool.true_eq,if_false,if_true] <;> rfl

end StoredEager
end Ohlc
