import RankedStore.ExecRoot
set_option autoImplicit false
namespace Ohlc.RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena CanonicalArena MatrixStore

theorem closure_metadata_capacity (I : Instance) (b : Nat) : 300000*(N I+1)^6<2^(globalWidth I b) := by
  have power:=Nat.pow_le_pow_left (count_power_bound I) 6
  have eq : (2^(countLog I))^6=2^(6*countLog I):=by rw [←Nat.pow_mul];congr 1;omega
  rw [eq] at power
  have scaled:=Nat.mul_le_mul (show 300000≤524288 by decide) power
  have same : 524288*2^(6*countLog I)=2^(6*countLog I+19):=by
    rw [Nat.pow_add];change 524288*2^(6*countLog I)=2^(6*countLog I)*524288;ac_rfl
  rw [same] at scaled
  have step : 2^(6*countLog I+19)<2^(6*countLog I+20):=
    Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  have exponent : 6*countLog I+20≤globalWidth I b:=by dsimp only [globalWidth,combinedWidth];omega
  have mono:=Nat.pow_le_pow_right (by decide : 0<2) exponent
  omega

theorem closure_metadata_width (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (actualClosureExec I b fit c neg).heap.allocatedWords<2^(globalWidth I b) ∧
    natWidth (actualClosureExec I b fit c neg).heap.allocatedWords≤80*combinedWidth I b ∧
    (∀m,m≤(Bridge.vertices I).length→natWidth m≤80*combinedWidth I b) := by
  have words:=actual_closure_words I b fit c neg
  rw [←actual_closure_exec_eq] at words
  have small:=Nat.lt_of_le_of_lt words (closure_metadata_capacity I b)
  have width:=nat_width_of_magnitude _ _ (global_width_positive I b) small
  refine ⟨small,Nat.le_trans width (global_width_linear I b),?_⟩
  intro m hm
  have dim:=global_dimension I b (Bridge.vertices I).length (canonical_size I)
  have h : m<2^(globalWidth I b):=by dsimp only [Dimension] at dim;omega
  exact Nat.le_trans (nat_width_of_magnitude _ _ (global_width_positive I b) h) (global_width_linear I b)
end Ohlc.RankedStore
