import Preparation1A.Costs

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Preparation1A
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

def evaluate (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) : Accounted I b c :=
  let input:=Frontend.typedInputs I b c
  let result:=assemble I b fit input.value.cache c pad neg input.value.indexed
  {result with bitOperations:=input.bitOperations+result.bitOperations+16*fee (globalWidth I b)}

theorem expected_prefix (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool) :
    expected I C c pad neg (indexFront I b C c).value=(queryPrefix I b C c pad neg).value := by
  simp only [expected,indexFront,queryPrefix,scatter_preparation_value,packed_rank_list_value]

theorem evaluate_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value := by
  change (assemble I b fit (Frontend.typedInputs I b c).value.cache c pad neg (Frontend.typedInputs I b c).value.indexed).value=_
  rw [assembly_value]
  change expected I (cacheBits I).value c pad neg (indexFront I b (cacheBits I).value c).value=_
  rw [expected_prefix,query_prefix_value,cache_bits_value]

theorem evaluate_counter_bound (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).bitOperations≤60000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have front:=Frontend.typed_inputs_bound I b fit c
  have body:=assembly_bound I b fit (Frontend.typedInputs I b c).value.cache c pad neg
    (Frontend.typedInputs I b c).value.indexed
  have raise:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 21008000000 4 5 (by decide))
  have fees:=global_fee_linear I b
  have positive : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  have lift:=Nat.mul_le_mul_right (256000000*(combinedWidth I b)^2) positive
  change (Frontend.typedInputs I b c).bitOperations+_+16*fee (globalWidth I b)≤_
  simp only [Nat.one_mul,Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^5) 256000000] at front body raise fees lift ⊢
  omega

theorem evaluate_matrix_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let input:=(Frontend.typedInputs I b c).value
    PairRep (evaluate I b fit c pad neg).heap (evaluate I b fit c pad neg).matrixRefs
      (global_dimension I b input.indexed.vertices.length (Loop.supplied_vertices_size I _ input.indexed.agrees))
      (prepareWork I input.cache c pad neg input.indexed.vertices input.indexed.agrees).value :=
  assembly_stored_matrices I b fit (Frontend.typedInputs I b c).value.cache c pad neg (Frontend.typedInputs I b c).value.indexed

theorem evaluate_rank_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let input:=(Frontend.typedInputs I b c).value
    RankRep (evaluate I b fit c pad neg).heap (evaluate I b fit c pad neg).rankPointer
      (rankListBits I b input.cache input.indexed.vertices).value
      (rank_space I b input.cache input.indexed.vertices input.indexed.agrees) 4 :=
  assembly_stored_ranks I b fit (Frontend.typedInputs I b c).value.cache c pad neg (Frontend.typedInputs I b c).value.indexed

theorem evaluate_segment_capacity (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).heap.next<2^(globalWidth I b) :=
  assembly_capacity I b fit (Frontend.typedInputs I b c).value.cache c pad neg (Frontend.typedInputs I b c).value.indexed

theorem evaluate_stored_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).heap.allocatedWords≤168000*(N I+1)^5 :=
  assembly_words I b fit (Frontend.typedInputs I b c).value.cache c pad neg (Frontend.typedInputs I b c).value.indexed

theorem evaluate_stored_bits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).heap.allocatedWords*globalWidth I b≤
      13440000*(N I+1)^5*combinedWidth I b := by
  have h:=Nat.mul_le_mul (evaluate_stored_words I b fit c pad neg) (global_width_linear I b)
  have normal : (168000*(N I+1)^5)*(80*combinedWidth I b)=13440000*(N I+1)^5*combinedWidth I b:=by
    calc
      _=(168000*80)*(N I+1)^5*combinedWidth I b:=by ac_rfl
      _=_:=rfl
  rw [normal] at h
  exact h

/-- A partial A1 root: complete VALUE and a closed composed COUNTER, plus
    concrete storage facts for matrices/ranks. It does NOT assert operational
    realisation of the typed frontend/readout buffers or total A1 bit cost. -/
theorem preparation_counter_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (evaluate I b fit c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value ∧
    (evaluate I b fit c pad neg).bitOperations≤60000000000000*(N I+1)^5*(combinedWidth I b)^2 ∧
    (evaluate I b fit c pad neg).heap.next<2^(globalWidth I b) ∧
    (evaluate I b fit c pad neg).heap.allocatedWords≤168000*(N I+1)^5 :=
  ⟨evaluate_value I b fit c pad neg,evaluate_counter_bound I b fit c pad neg,
    evaluate_segment_capacity I b fit c pad neg,evaluate_stored_words I b fit c pad neg⟩

end Preparation1A
end Ohlc
