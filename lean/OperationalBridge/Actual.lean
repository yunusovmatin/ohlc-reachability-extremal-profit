import OperationalBridge.Transfer

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Ohlc
namespace PreparationBridge
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Polynomial room for three preparation readout allocations. -/
theorem actual_readout_room (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (Preparation1A.evaluate I b fit c pad neg).heap.next+3<2^(globalWidth I b) := by
  let input:=(Frontend.typedInputs I b c).value
  have loop:=Loop.execute_next I b fit input.cache c pad neg input.indexed.vertices input.indexed.agrees
  have count:=actual_candidate_count I input.cache c
  have pk:=Preparation1A.ranks_next I b fit input.cache input.indexed.vertices input.indexed.agrees
    (Loop.execute I b fit input.cache c pad neg input.indexed.vertices input.indexed.agrees).1.heap
    (Preparation1A.loop_rank_room I b fit input.cache c pad neg input.indexed.vertices input.indexed.agrees)
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  change (Preparation1A.ranks I b fit input.cache input.indexed.vertices input.indexed.agrees
    (Loop.execute I b fit input.cache c pad neg input.indexed.vertices input.indexed.agrees).1.heap
    (Preparation1A.loop_rank_room I b fit input.cache c pad neg input.indexed.vertices input.indexed.agrees)).heap.next+3<_
  rw [pk]
  omega

/-- Explicitly HYBRID: this retains the old typed frontend/evaluator. It is
    only used to instantiate the new readout-refinement lemmas on actual data.
    It is not an operational replacement for whole preparation. -/
def hybridReadout (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) : Action (globalWidth I b) (Storage.Matrices (globalWidth I b) × Word (globalWidth I b)) :=
  let old:=Preparation1A.evaluate I b fit c pad neg
  let count:=readWord old.heap old.matrixRefs.zero ⟨1,by have h:=global_large I b; omega⟩
  let lengthEq : count.value.val=(Frontend.typedInputs I b c).value.indexed.vertices.length :=
    (Preparation1A.evaluate_matrix_rep I b fit c pad neg).zero.length
  let dimension:=global_dimension I b count.value.val (by
    rw [lengthEq]
    exact Loop.supplied_vertices_size I _ (Frontend.typedInputs I b c).value.indexed.agrees)
  let result:=transfer old.heap (Preparation1A.large4 I b) old.matrixRefs old.rankPointer
    dimension (actual_readout_room I b fit c pad neg)
  ⟨result.value,result.heap,count.bitOperations+result.bitOperations+8*fee (globalWidth I b)⟩

/-- The native count in this equation is specification-only: the actual program
    reads the stored outer length and charges it and fixed record/control work. -/
theorem hybrid_readout_formula (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    hybridReadout I b fit c pad neg=
      let old:=Preparation1A.evaluate I b fit c pad neg
      let input:=(Frontend.typedInputs I b c).value
      let out:=transfer old.heap (Preparation1A.large4 I b) old.matrixRefs old.rankPointer
        (global_dimension I b input.indexed.vertices.length
          (Loop.supplied_vertices_size I _ input.indexed.agrees)) (actual_readout_room I b fit c pad neg)
      ⟨out.value,out.heap,fee (globalWidth I b)+out.bitOperations+8*fee (globalWidth I b)⟩ := by
  have eq:=(Preparation1A.evaluate_matrix_rep I b fit c pad neg).zero.length
  have congruent : ∀(n m : Nat),n=m → ∀(dn : Dimension (globalWidth I b) n)
      (dm : Dimension (globalWidth I b) m),
      transfer (Preparation1A.evaluate I b fit c pad neg).heap (Preparation1A.large4 I b)
        (Preparation1A.evaluate I b fit c pad neg).matrixRefs
        (Preparation1A.evaluate I b fit c pad neg).rankPointer dn (actual_readout_room I b fit c pad neg)=
      transfer (Preparation1A.evaluate I b fit c pad neg).heap (Preparation1A.large4 I b)
        (Preparation1A.evaluate I b fit c pad neg).matrixRefs
        (Preparation1A.evaluate I b fit c pad neg).rankPointer dm (actual_readout_room I b fit c pad neg) := by
    intro n m same dn dm
    subst m
    rfl
  dsimp only [hybridReadout,readWord]
  rw [congruent _ _ eq]


theorem actual_readout_rep (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    let input:=(Frontend.typedInputs I b c).value
    let out:=hybridReadout I b fit c pad neg
    PairRep out.heap out.value.1
      (global_dimension I b input.indexed.vertices.length (Loop.supplied_vertices_size I _ input.indexed.agrees))
      (prepareWork I input.cache c pad neg input.indexed.vertices input.indexed.agrees).value ∧
    RankRep out.heap out.value.2 (rankListBits I b input.cache input.indexed.vertices).value
      (Preparation1A.rank_space I b input.cache input.indexed.vertices input.indexed.agrees) 4 := by
  let input:=(Frontend.typedInputs I b c).value
  let old:=Preparation1A.evaluate I b fit c pad neg
  rw [hybrid_readout_formula]
  exact transfer_rep old.heap (Preparation1A.large4 I b) old.matrixRefs old.rankPointer
    (global_dimension I b input.indexed.vertices.length (Loop.supplied_vertices_size I _ input.indexed.agrees))
    (actual_readout_room I b fit c pad neg) _ (Preparation1A.evaluate_matrix_rep I b fit c pad neg)
    _ (rank_list_length I b input.cache input.indexed.vertices)
    (Preparation1A.rank_space I b input.cache input.indexed.vertices input.indexed.agrees) 4
    (Preparation1A.evaluate_rank_rep I b fit c pad neg)

theorem actual_readout_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (hybridReadout I b fit c pad neg).bitOperations≤6000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  let input:=(Frontend.typedInputs I b c).value
  have size:=Loop.supplied_vertices_size I input.indexed.vertices input.indexed.agrees
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have factor : 9*input.indexed.vertices.length+40≤328*(N I+1)^2:=by omega
  have mul:=Nat.mul_le_mul factor (global_fee_linear I b)
  have counter:=transfer_cost (Preparation1A.evaluate I b fit c pad neg).heap
    (Preparation1A.large4 I b) (Preparation1A.evaluate I b fit c pad neg).matrixRefs
    (Preparation1A.evaluate I b fit c pad neg).rankPointer
    (global_dimension I b input.indexed.vertices.length size) (actual_readout_room I b fit c pad neg)
  have norm : (328*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=
      5248000000*(N I+1)^2*(combinedWidth I b)^2:=by
    calc
      _=(328*16000000)*(N I+1)^2*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [norm] at mul
  have extended:=Nat.add_le_add_left counter (fee (globalWidth I b))
  have enlarged:=Nat.add_le_add_right extended (8*fee (globalWidth I b))
  have bundled : fee (globalWidth I b)+
      (transfer (Preparation1A.evaluate I b fit c pad neg).heap (Preparation1A.large4 I b)
        (Preparation1A.evaluate I b fit c pad neg).matrixRefs
        (Preparation1A.evaluate I b fit c pad neg).rankPointer
        (global_dimension I b input.indexed.vertices.length size)
        (actual_readout_room I b fit c pad neg)).bitOperations+8*fee (globalWidth I b)≤
      (9*input.indexed.vertices.length+40)*fee (globalWidth I b) := by
    simp only [Nat.add_mul] at enlarged ⊢
    omega
  rw [hybrid_readout_formula]
  change _≤_
  exact Nat.le_trans bundled (Nat.le_trans mul (Nat.mul_le_mul_right _ (by omega : 5248000000*(N I+1)^2≤6000000000*(N I+1)^2)))

/-- This adds the NEW buffer allocation/read/write work, instead of calling it
    free or assuming it was included in the old hybrid counter. It remains a
    counter bound, not the missing whole-preparation operational A1 theorem. -/
theorem extended_counter_bound (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (Preparation1A.evaluate I b fit c pad neg).bitOperations+
      (hybridReadout I b fit c pad neg).bitOperations≤61000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have a:=Preparation1A.evaluate_counter_bound I b fit c pad neg
  have bnd:=actual_readout_cost I b fit c pad neg
  have rise:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 6000000000 2 5 (by decide))
  simp only [Nat.mul_assoc] at a bnd rise ⊢
  omega

theorem actual_readout_capacity (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (hybridReadout I b fit c pad neg).heap.next<2^(globalWidth I b) := by
  rw [hybrid_readout_formula]
  dsimp only
  rw [transfer_next]
  exact actual_readout_room I b fit c pad neg

theorem actual_readout_words (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (hybridReadout I b fit c pad neg).heap.allocatedWords≤169000*(N I+1)^5 := by
  let input:=(Frontend.typedInputs I b c).value
  have old:=Preparation1A.evaluate_stored_words I b fit c pad neg
  have size:=Loop.supplied_vertices_size I input.indexed.vertices input.indexed.agrees
  have rise:=raise_degree (show 0<N I+1 by omega) 96 2 5 (by decide)
  have one : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  rw [hybrid_readout_formula]
  dsimp only
  rw [transfer_words]
  change (Preparation1A.evaluate I b fit c pad neg).heap.allocatedWords+3*input.indexed.vertices.length+6≤_
  omega

/-- Partial root: actual stored READOUT buffer replacement and its charge.
    The old evaluator and its native values are still runtime dependencies. -/
theorem actual_readout_extension_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    (Preparation1A.evaluate I b fit c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value ∧
    (hybridReadout I b fit c pad neg).heap.next<2^(globalWidth I b) ∧
    (hybridReadout I b fit c pad neg).heap.allocatedWords≤169000*(N I+1)^5 ∧
    (Preparation1A.evaluate I b fit c pad neg).bitOperations+
      (hybridReadout I b fit c pad neg).bitOperations≤61000000000000*(N I+1)^5*(combinedWidth I b)^2 :=
  ⟨Preparation1A.evaluate_value I b fit c pad neg,actual_readout_capacity I b fit c pad neg,
    actual_readout_words I b fit c pad neg,extended_counter_bound I b fit c pad neg⟩

/-- Joint local refinement contract. All representations concern actual new
    readout buffers, but their producer is the explicit hybrid evaluator.
    This is NOT the requested whole-A1 operational preparation root. -/
theorem readout_refinement_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    let input:=(Frontend.typedInputs I b c).value
    let out:=hybridReadout I b fit c pad neg
    (Preparation1A.evaluate I b fit c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value ∧
    PairRep out.heap out.value.1
      (global_dimension I b input.indexed.vertices.length (Loop.supplied_vertices_size I _ input.indexed.agrees))
      (prepareWork I input.cache c pad neg input.indexed.vertices input.indexed.agrees).value ∧
    RankRep out.heap out.value.2 (rankListBits I b input.cache input.indexed.vertices).value
      (Preparation1A.rank_space I b input.cache input.indexed.vertices input.indexed.agrees) 4 ∧
    out.heap.next<2^(globalWidth I b) ∧ out.heap.allocatedWords≤169000*(N I+1)^5 ∧
    (Preparation1A.evaluate I b fit c pad neg).bitOperations+out.bitOperations≤
      61000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have reps:=actual_readout_rep I b fit c pad neg
  exact ⟨Preparation1A.evaluate_value I b fit c pad neg,reps.1,reps.2,
    actual_readout_capacity I b fit c pad neg,actual_readout_words I b fit c pad neg,
    extended_counter_bound I b fit c pad neg⟩

end PreparationBridge
end Ohlc
