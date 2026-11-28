import Ohlc.StoredEagerRoot
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem stored_cursor_widths (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) :
    (∀n≤ctx.refs.criticalCount.val,natWidth n≤globalWidth I b) ∧
    (∀n≤ctx.parameters.count,natWidth n≤globalWidth I b) ∧
    (∀i≤N I+1,natWidth i≤globalWidth I b) ∧
    ctx.refs.prices.val<2^(globalWidth I b) ∧ ctx.refs.critical.val<2^(globalWidth I b) ∧
    Fits (globalWidth I b) (.finite ctx.parameters.E) ∧ Fits (globalWidth I b) (.finite ctx.parameters.d) ∧
    ctx.parameters.K<2^(globalWidth I b) := by
  have qpos:=global_width_positive I b
  have pf:=original_parameters_fit I b fit
  refine ⟨?_,?_,?_,ctx.refs.prices.isLt,ctx.refs.critical.isLt,?_,?_,?_⟩
  · intro n hn
    exact nat_width_of_magnitude n _ qpos (Nat.lt_of_le_of_lt hn ctx.refs.criticalCount.isLt)
  · intro n hn
    rw [rep.1] at hn
    exact Nat.le_trans (bounded_index_width I b n (by change n≤N I at hn; omega)) (word_budget_global I b).1
  · intro i hi; exact Nat.le_trans (bounded_index_width I b i hi) (word_budget_global I b).1
  · rw [rep.1]; exact pf.1
  · rw [rep.1]; exact pf.2.1
  · rw [rep.1]; exact pf.2.2.1

theorem stored_eager_checker_verified (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (cache : Word (globalWidth I b)) (C : Cache I) (cacheRep : CacheRep I H (global_large I b) cache C)
    (ptr : Word (globalWidth I b)) (c : Component) (pad : Bool) (e : Code) (es : List Code)
    (codes : CodesRep H (global_large I b) ptr (e::es)) (generated : e∈CandidateArena.reference I c) :
    (check I H (global_large I b) cache C cacheRep ptr c pad).value.1=(EagerBit.evaluateBits I C c pad e).value ∧
    (check I H (global_large I b) cache C cacheRep ptr c pad).heap=H ∧
    CodesRep H (global_large I b) (check I H (global_large I b) cache C cacheRep ptr c pad).value.2 es ∧
    (check I H (global_large I b) cache C cacheRep ptr c pad).bitOperations≤32000000000000*(N I+1)*(combinedWidth I b)^2 ∧
    (∀s∈integerCatalogue I C e,∀x∈s,intWidth x≤globalWidth I b) ∧
    (∀i∈naturalCatalogue I C e,natWidth i≤globalWidth I b) := by
  have root:=stored_checker_root I b fit H cache C cacheRep ptr c pad e es codes generated
  have width:=generated_operand_widths I b fit C c e generated
  exact ⟨root.1,root.2.2.1,root.2.1,root.2.2.2.2.2,width.1,width.2.1⟩

/-- A uniform bound on transient syntax; it does not assume legality or price bounds. -/
theorem temporary_syntax_shapes (P : Params) (bar : Candle) (l : Live) (f : Int) (z : Bool) :
    testNodes (noStopTest P bar l)≤100 ∧ testNodes (firstTest P bar l f)≤100 ∧
    testNodes (finalTest P bar z f)≤100 ∧ testNodes (liveTest P f l)≤100 ∧
    testNodes (lossTest P f)≤100 ∧ testNodes (highTest bar l f)≤100 ∧ testNodes (exitTest P f)≤100 := by
  cases l <;> dsimp only [noStopTest,firstTest,finalTest,liveTest,lossTest,highTest,exitTest,testNodes,exprNodes] <;> omega

theorem temporary_gain_shape (P : Params) (p : Int) (e : Code) : exprNodes (gainExpr P p e)≤5 := by
  cases e with
  | marking l=>cases l <;> dsimp only [gainExpr,exprNodes] <;> omega
  | _=>dsimp only [gainExpr,exprNodes]; omega

end StoredEager
end Ohlc
