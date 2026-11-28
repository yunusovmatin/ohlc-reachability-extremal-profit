import PowerStore.StorageBounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore
attribute [local irreducible] closureExec resourceCore readEncoded numericalCore

theorem numerical_core_width {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
 (a u labels : Word q) (x : Word q) (start finish : Fin n)
 (safe : NumericalSafe H a u dim x.val) (room : H.next+numericalNodes n x.val<2^q) (live : labels.val<H.next) :
 wordWidth (numericalCore H large dim a u labels x start finish safe room live).result.value≤q+3 := by
 rw [numericalCore.eq_def]
 dsimp only
 exact wire_width (by cases q with | zero=>simp at large | succ k=>omega) _

theorem prepared_scalar_width (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg)
 (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
 wordWidth (numericalPrepared I b fit H ref c neg ready room).value≤globalWidth I b+3 := by
 rw [numericalPrepared.eq_def]
 dsimp only
 exact numerical_core_width _ _ _ _ _ _ _ _ _ _ _ _

theorem actual_scalar_width (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 wordWidth (actualNumerical I b fit c neg).value≤globalWidth I b+3 := by
 rw [actualNumerical.eq_def]
 dsimp only
 exact prepared_scalar_width I b fit _ _ c neg _ _

/-- Complete one-query A2 root. The counter begins at the completed A1 heap;
 A1's preserved preparation counter is supplied separately for later composition. -/
theorem complete_one_query_numerical_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
 let prep:=StoredPreparation.prepare I b fit c true neg
 let out:=actualNumerical I b fit c neg
 let n:=(Bridge.vertices I).length
 let t:=budget I.params c
 let k:=ceilLog2 (I.params.K+1)
 out.value=preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value t ∧
 Extension prep.heap out.heap ∧
 out.heap.next≤11000*(N I+1)^4*(k+1) ∧ out.heap.next<2^(globalWidth I b) ∧
 out.heap.allocatedWords≤400000*(N I+1)^6*(k+1) ∧ out.heap.allocatedWords<2^(globalWidth I b) ∧
 out.heap.allocatedWords*globalWidth I b≤32000000*(N I+1)^6*(k+1)*combinedWidth I b ∧
 wordWidth out.value≤globalWidth I b+3 ∧
 out.bitOperations≤16384*(n+1)^3*(binaryDepth t+1)*fee (globalWidth I b) ∧
 out.bitOperations≤20000000000000000*(N I+1)^6*k*(combinedWidth I b)^2 ∧
 prep.bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 ∧
 (∀addr : Address (globalWidth I b),decodeAddress (globalWidth I b) (encodeAddress addr).1 (encodeAddress addr).2=some addr ∧
  natWidth (encodeAddress addr).1+natWidth (encodeAddress addr).2≤160*combinedWidth I b) := by
 have base:=actual_numerical_basic I b fit c neg
 have words:=actual_numerical_words I b fit c neg
 exact ⟨base.1,base.2.1,actual_numerical_next I b fit c neg,base.2.2.2.1,words,
  Nat.lt_of_le_of_lt words (numerical_word_capacity I b),actual_numerical_storage_bits I b fit c neg,
  actual_scalar_width I b fit c neg,base.2.2.2.2.2,actual_numerical_input_cost I b fit c neg,
  prepare_cost I b fit c true neg,fun addr=>⟨decode_encode_address addr,
   Nat.le_trans (address_width (global_width_positive I b) addr) (by have h:=global_width_linear I b;omega)⟩⟩
end Ohlc.PowerStore
