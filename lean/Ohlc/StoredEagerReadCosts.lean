import Ohlc.StoredEagerScalarCosts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem magnitude_fits (I : Instance) (b : Nat) (x : Int) (hx : x.natAbs≤2^b) : Fits (globalWidth I b) (.finite x) := by
  have cap:=Nat.pow_le_pow_right (by decide : 0<2) (global_width_covers_price I b)
  have big : 2^b<2^(b+4) := by rw [Nat.pow_add]; have p:=Nat.two_pow_pos b; omega
  change x.natAbs<2^(globalWidth I b); omega

theorem critical_scan_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (x : Int) (hx : x.natAbs≤2^b) :
    (member H (global_large I b) ctx.refs.criticalCount.val ctx.refs.critical x).bitOperations≤7200*(N I+1)*fee (globalWidth I b) := by
  rw [rep.2.2.2]
  have bound:=member_cost H (global_large I b) I.critical ctx.refs.critical rep.2.2.1 x (magnitude_fits I b x hx)
    (fun y hy=>critical_word_fits I b fit y hy)
  have count:=instance_critical_bound I
  have more:=Nat.mul_le_mul_right (fee (globalWidth I b)) (show 20*I.critical.length+4≤7200*(N I+1) by change I.critical.length≤24*N I+3 at count; omega)
  exact Nat.le_trans bound more

theorem retained_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (l : Live) (hl : LiveBound (2^b) l) :
    (retainedBits I H (global_large I b) ctx rep l).bitOperations≤8000*(N I+1)*fee (globalWidth I b) := by
  have controls:=fee_controls _ (global_width_positive I b)
  cases l with
  | waiting=>dsimp only [retainedBits,boolBits]; simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]; omega
  | active h=>exact Nat.le_trans (critical_scan_bound I b fit H ctx rep h hl) (Nat.mul_le_mul_right _ (by omega))

theorem bar_bits_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) (i : Nat) :
    CandleBound (2^b) (readCandle I H (global_large I b) ctx rep i).value := by
  rw [read_candle_value]; exact bar_bound I b fit i

theorem bar_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) (i : Nat) (hi : i≤N I+1) :
    (readCandle I H (global_large I b) ctx rep i).bitOperations≤1000*(N I+1)*fee (globalWidth I b) := by
  have cost:=read_candle_cost I H (global_large I b) ctx rep i
  have extra:=Nat.mul_le_mul_right (fee (globalWidth I b)) (show 64*N I+92≤1000*(N I+1) by omega)
  exact Nat.le_trans cost extra

theorem boundary_bits_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) (i : Nat) :
    (boundary H (global_large I b) ctx i).value.natAbs≤2^b := by
  rw [boundary_value I H (global_large I b) ctx rep i]; exact boundary_magnitude I b fit i

theorem boundary_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) (i : Nat) (hi : i≤N I+1) :
    (boundary H (global_large I b) ctx i).bitOperations≤1200*(N I+1)*fee (globalWidth I b) := by
  have cost:=boundary_cost I H (global_large I b) ctx rep i
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ (by omega))

theorem origin_semantics (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (e : Code) : (originBits I H large ctx rep e).value=source I e := by
  rw [origin_value I H large ctx rep (buildCache I).value,EagerBit.origin_bits_value,Preparation.origin_value]

theorem dest_semantics (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (e : Code) : (destBits I H large ctx rep e).value=target I e := by
  rw [dest_value I H large ctx rep (buildCache I).value,EagerBit.dest_bits_value,destination_value]

theorem gain_semantics (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (e : Code) : (gainBits I H large ctx rep e).value=weight I e := by
  rw [gain_value I H large ctx rep (buildCache I).value,EagerBit.gain_bits_value,Preparation.gain_value]

theorem increment_bits_bound (I : Instance) (b i : Nat) (hi : i≤N I+1) :
    (indexAddBits i 1).bitOperations≤72*fee (globalWidth I b) := by
  have bound:=school_linear_bound (natWidth i) (natWidth 1) (globalWidth I b) (global_width_positive I b)
    (Nat.le_trans (bounded_index_width I b i hi) (word_budget_global I b).1)
    (by rw [natural_one_width]; exact global_width_positive I b)
  exact Nat.le_trans bound (Nat.mul_le_mul_left 72 (fee_controls _ (global_width_positive I b)).1)

end StoredEager
end Ohlc
