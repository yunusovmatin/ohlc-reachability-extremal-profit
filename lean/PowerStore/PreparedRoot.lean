import PowerStore.Prepared
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore

theorem prepared_charge (n t F C : Nat) (h : C≤8192*(n+1)^3*(binaryDepth t+1)*F) :
 44*F+29*F+C+32*F≤16384*(n+1)^3*(binaryDepth t+1)*F := by
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 have d : 1≤binaryDepth t+1:=by omega
 grind

theorem prepared_numerical_root (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg)
 (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
 let n:=(Bridge.vertices I).length
 let t:=budget I.params c
 let out:=numericalPrepared I b fit H ref c neg ready room
 out.value=preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value t ∧
 Extension H out.heap ∧ out.heap.next≤H.next+numericalNodes n t ∧
 out.heap.next<2^(globalWidth I b) ∧ out.heap.allocatedWords≤H.allocatedWords+numericalWords n t ∧
 out.bitOperations≤16384*(n+1)^3*(binaryDepth t+1)*fee (globalWidth I b) := by
 let n:=(Bridge.vertices I).length
 let dim:=global_dimension I b n (canonical_size I)
 let read:=loadPrepared H ref (record_space I b)
 let quota:=readBudget H (global_large I b) read.value
 let sf:=canonical_start_fit I b H ref c neg ready
 let ff:=canonical_finish_fit I b H ref c neg ready
 let start : Fin n:=⟨read.value.start.val,sf⟩
 let finish : Fin n:=⟨read.value.finish.val,ff⟩
 have canonicalRoom : H.next+numericalNodes n quota.value.val<2^(globalWidth I b):=by
  rw [loaded_count I b H ref c neg ready] at room;exact room
 let core:=numericalCore H (global_large I b) dim read.value.zero read.value.one read.value.labels quota.value
   start finish (canonicalNumericalSafe I b fit H ref c neg ready) canonicalRoom (loaded_ranks I b H ref c neg ready).live
 let action : Action (globalWidth I b) Weight:=core.result
 have mats:=loaded_matrices I b H ref c neg ready
 have labels:=label_view_rank_rep H read.value.labels dim (preparedView I c neg).labels
   (queryRankSpace I b c (preparedView I c neg)) (loaded_ranks I b H ref c neg ready)
 have sem : action.value=(NumericalBit.core (globalWidth I b) (preparedView I c neg).matrices.zero
   (preparedView I c neg).matrices.one (labelView H read.value.labels dim) start finish quota.value.val).value :=
  numerical_core_exact H (global_large I b) dim read.value.zero read.value.one read.value.labels quota.value
   start finish (canonicalNumericalSafe I b fit H ref c neg ready) canonicalRoom (loaded_ranks I b H ref c neg ready).live
   (preparedView I c neg).matrices.zero (preparedView I c neg).matrices.one mats.zero mats.one
 have se : start=(preparedView I c neg).start:=Fin.ext (loaded_facts I b H ref c neg ready).start_eq
 have fe : finish=(preparedView I c neg).finish:=Fin.ext (loaded_facts I b H ref c neg ready).finish_eq
 have qe : quota.value.val=budget I.params c:=loaded_budget_value I b H ref c neg ready
 rw [labels,se,fe,qe] at sem
 have nativeEq : (NumericalBit.core (globalWidth I b) (preparedView I c neg).matrices.zero (preparedView I c neg).matrices.one
   (preparedView I c neg).labels (preparedView I c neg).start (preparedView I c neg).finish (budget I.params c)).value=
   preparedScalar I c (queryPreparation I (buildCache I).value c true neg).value (budget I.params c) := by
  rw [prepared_view_exact I c neg]
  exact (NumericalBit.actual_core_counter I b fit (buildCache I).value c neg (budget I.params c) (budget_le_quota I.params c)).1
 have sem2:=sem.trans nativeEq
 have next : action.heap.next≤H.next+numericalNodes n quota.value.val:=core.next_le
 have words : action.heap.allocatedWords≤H.allocatedWords+numericalWords n quota.value.val:=core.words_le
 have cost:=prepared_charge n quota.value.val (fee (globalWidth I b)) action.bitOperations core.charged
 have cap:=Nat.lt_of_le_of_lt next canonicalRoom
 rw [qe] at next words cost
 rw [numerical_prepared_formula I b fit H ref c neg ready room canonicalRoom]
 dsimp only
 refine ⟨sem2,core.extended,next,cap,words,?_⟩
 rw [load_prepared_cost,budget_read_cost]
 exact cost
end Ohlc.PowerStore
