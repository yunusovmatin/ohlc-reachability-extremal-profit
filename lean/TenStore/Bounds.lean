import TenStore.Evaluate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore
attribute [local irreducible] fullQuery storeDirectory assemble readResults

theorem ten_query_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
 (runTen I b fit).bitOperations≤1000000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2+128*fee (globalWidth I b) := by
 have a:=query_cost I b fit .markedLive false;have bq:=query_cost I b fit .markedNonloss false;have c:=query_cost I b fit .markedLoss false
 have d:=query_cost I b fit .markedLive true;have e:=query_cost I b fit .markedNonloss true;have f:=query_cost I b fit .markedLoss true
 have g:=query_cost I b fit .quotaNonloss false;have h:=query_cost I b fit .quotaLoss false
 have i:=query_cost I b fit .quotaNonloss true;have j:=query_cost I b fit .quotaLoss true
 rw [runTen.eq_def]
 dsimp only
 simp only [Nat.mul_assoc] at a bq c d e f g h i j ⊢
 omega

theorem evaluate_cost_composition (I : Instance) (b : Nat) (fit : InputFits I b) :
 (evaluate I b fit).bitOperations≤(runTen I b fit).bitOperations+4096*fee (globalWidth I b) := by
 let qs:=runTen I b fit
 let dir:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory dir.heap (directorySpace I b) dir.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 let result:=assemble qs.heaps dir.heap (global_large I b) (directorySpace I b) dir.value valid (loadedSafe I b fit) (outputRoom I b qs.refs)
 have d:=directory_cost (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 have a:=assemble_cost qs.heaps dir.heap (global_large I b) (directorySpace I b) dir.value valid (loadedSafe I b fit) (outputRoom I b qs.refs)
 have r:=read_results_cost result.heap (global_large I b) result.value
 rw [evaluate.eq_def]
 change qs.bitOperations+dir.bitOperations+result.bitOperations+
  (readResults result.heap (global_large I b) result.value).bitOperations+128*fee (globalWidth I b)≤
  qs.bitOperations+4096*fee (globalWidth I b)
 change dir.bitOperations≤512*fee (globalWidth I b) at d
 change result.bitOperations≤2048*fee (globalWidth I b) at a
 omega

theorem evaluate_bit_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
 (evaluate I b fit).bitOperations≤2000000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
 have composition:=evaluate_cost_composition I b fit
 have queries:=ten_query_cost I b fit
 have fee:=global_fee_linear I b
 have oneA:=Nat.one_le_pow 6 (N I+1) (by omega)
 have kp:=quota_depth_positive I
 have one:=Nat.mul_le_mul oneA kp
 have slack:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 1000000000000000000 one)
 simp only [Nat.mul_assoc,Nat.one_mul] at composition queries slack fee ⊢
 omega

def totalWords {q : Nat} (out : Evaluation q) : Nat:=sum (map Heap.allocatedWords out.queries.heaps)+out.output.allocatedWords

theorem per_arena_bounds (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
 let H:=get (evaluate I b fit).queries.heaps i
 H.next≤12000*(N I+1)^4*(ceilLog2 (I.params.K+1)+1) ∧ H.next<2^(globalWidth I b) ∧
 H.allocatedWords≤500000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) ∧ H.allocatedWords<2^(globalWidth I b) := by
 rw [evaluate_query_heaps,(run_ten_at I b fit i).1]
 exact ⟨query_next I b fit _ _,query_next_finite I b fit _ _,query_words I b fit _ _,query_words_finite I b fit _ _⟩

theorem total_words_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
 totalWords (evaluate I b fit)≤6000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
 have each : ∀i,get (map Heap.allocatedWords (evaluate I b fit).queries.heaps) i≤500000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1):=by
  intro i;rw [get_map];exact (per_arena_bounds I b fit i).2.2.1
 have sum:=sum_bound _ _ each
 have oneA:=Nat.one_le_pow 6 (N I+1) (by omega)
 have kp : 1≤ceilLog2 (I.params.K+1)+1:=by omega
 have one:=Nat.mul_le_mul oneA kp
 dsimp only [totalWords]
 rw [output_words]
 simp only [Nat.mul_assoc,Nat.one_mul] at sum one ⊢
 omega

theorem total_storage_bits (I : Instance) (b : Nat) (fit : InputFits I b) :
 totalWords (evaluate I b fit)*globalWidth I b≤480000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b := by
 have h:=Nat.mul_le_mul (total_words_bound I b fit) (global_width_linear I b)
 have norm : (6000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1))*(80*combinedWidth I b)=
  480000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b:=by
  calc
   _=(6000000*80)*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b:=by ac_rfl
   _=_:=rfl
 rw [norm] at h;exact h
end Ohlc.TenStore
