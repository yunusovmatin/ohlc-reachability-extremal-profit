import Ohlc.CacheComplete

set_option autoImplicit false
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

/-- Actual complete constructor; returns the stored cache root, never a typed
    critical list or a decoded cache. All certificates erase. -/
def constructCache (I : Instance) (b : Nat) (fit : InputFits I b) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  (completeStage I b fit).result

theorem cache_rep_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    CacheRep I (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value (buildCache I).value :=
  (completeStage I b fit).represented

theorem cache_decoded_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    decodedCache (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value=
      originalFields I (buildCache I).value :=
  decoded_cache_exact I _ (global_large I b) _ _ (cache_rep_exact I b fit)

theorem cache_input_pointer (I : Instance) (b : Nat) (fit : InputFits I b) :
    (getCache (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value).value.prices=
      (observeInput I b fit).value.1 := (completeStage I b fit).input_pointer

theorem cache_extends_input (I : Instance) (b : Nat) (fit : InputFits I b) :
    Extension (observeInput I b fit).heap (constructCache I b fit).heap := (completeStage I b fit).extended

theorem cache_preserves_input (I : Instance) (b : Nat) (fit : InputFits I b) :
    PricesRep (constructCache I b fit).heap (global_large I b) (observeInput I b fit).value.1 (observedPrices I.bars) :=
  prices_rep_extension (cache_extends_input I b fit) (global_large I b) _ _ (observed_input_rep I b fit)

theorem cache_next_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).heap.next≤52*N I+9 := (completeStage I b fit).next_le

theorem cache_word_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).heap.allocatedWords≤260*N I+46 := (completeStage I b fit).words_le

theorem cache_capacity (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).heap.next<2^(globalWidth I b) := by
  have cap:=cache_linear_capacity I b
  have n:=cache_next_bound I b fit
  omega

theorem cache_raw_charge (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).bitOperations≤(2700*N I+600)*fee (globalWidth I b) := (completeStage I b fit).charge

theorem cache_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).bitOperations≤60000000000*(N I+1)*(combinedWidth I b)^2 := by
  have raw:=cache_raw_charge I b fit
  have f:=global_fee_linear I b
  have a : 2700*N I+600≤3750*(N I+1) := by omega
  have mul:=Nat.mul_le_mul a f
  calc
    _≤(2700*N I+600)*fee (globalWidth I b) := raw
    _≤(3750*(N I+1))*(16000000*(combinedWidth I b)^2) := mul
    _=(3750*16000000)*(N I+1)*(combinedWidth I b)^2 := by ac_rfl
    _=60000000000*(N I+1)*(combinedWidth I b)^2 := rfl

theorem cache_allocated_bits (I : Instance) (b : Nat) (fit : InputFits I b) :
    (constructCache I b fit).heap.allocatedWords*globalWidth I b≤25000*(N I+1)*combinedWidth I b := by
  have words:=cache_word_bound I b fit
  have small : (constructCache I b fit).heap.allocatedWords≤306*(N I+1) := by omega
  have m:=Nat.mul_le_mul small (global_width_linear I b)
  calc
    _≤(306*(N I+1))*(80*combinedWidth I b) := m
    _=(306*80)*(N I+1)*combinedWidth I b := by ac_rfl
    _≤25000*(N I+1)*combinedWidth I b := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      decide

theorem cache_counter_width (I : Instance) (b : Nat) (fit : InputFits I b) (k : Nat)
    (bound : k≤100*(N I+1)) : natWidth k≤globalWidth I b := by
  have cap:=cache_linear_capacity I b
  exact nat_width_of_magnitude k _ (global_width_positive I b) (by omega)

theorem all_raw_operand_widths (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∀x∈rawCritical (observedPrices I.bars) I.params.E I.params.d,intWidth x≤globalWidth I b+3 :=
  fun x hx=>fits_signed_width (global_large I b) x (raw_word_fits I b fit x hx)

theorem stored_critical_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    (decodedCache (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value).critical=I.critical := by
  rw [cache_decoded_exact]
  exact (buildCache I).value.critical_eq

/-- Scope: complete stored critical Cache only. Vertex construction, graph
    integration and matrix powering are not part of this theorem. -/
theorem complete_cache_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    CacheRep I (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value (buildCache I).value ∧
    decodedCache (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value=originalFields I (buildCache I).value ∧
    (decodedCache (constructCache I b fit).heap (global_large I b) (constructCache I b fit).value).critical=I.critical ∧
    Extension (observeInput I b fit).heap (constructCache I b fit).heap ∧
    (constructCache I b fit).heap.next≤52*N I+9 ∧
    (constructCache I b fit).heap.next<2^(globalWidth I b) ∧
    (constructCache I b fit).heap.allocatedWords≤260*N I+46 ∧
    (constructCache I b fit).bitOperations≤60000000000*(N I+1)*(combinedWidth I b)^2 ∧
    (∀x∈rawCritical (observedPrices I.bars) I.params.E I.params.d,intWidth x≤globalWidth I b+3) ∧
    (∀k,k≤100*(N I+1) → natWidth k≤globalWidth I b) :=
  ⟨cache_rep_exact I b fit,cache_decoded_exact I b fit,stored_critical_exact I b fit,
    cache_extends_input I b fit,cache_next_bound I b fit,cache_capacity I b fit,cache_word_bound I b fit,
    cache_bit_bound I b fit,all_raw_operand_widths I b fit,fun k hk=>cache_counter_width I b fit k hk⟩

end CacheArena
end Ohlc
