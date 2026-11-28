import RankedStore.ActualData

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

def closurePrepared (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+closureNodes (loadPrepared H ref (record_space I b)).value.count.val<2^(globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let read:=loadPrepared H ref (record_space I b)
  let core:=closureCore H (global_large I b) (loadedDimension I b H ref c neg ready) read.value.zero read.value.labels
    (3*2^b) (loadedZeroValid I b fit H ref c neg ready) room
    (by rw [loaded_count I b H ref c neg ready];exact closure_data_margin I b c neg)
  ⟨core.result.value,core.result.heap,read.bitOperations+core.result.bitOperations+32*fee (globalWidth I b)⟩

theorem closure_prepared_formula (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+closureNodes (loadPrepared H ref (record_space I b)).value.count.val<2^(globalWidth I b))
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (canonicalRoom : H.next+closureNodes (Bridge.vertices I).length<2^(globalWidth I b)) :
    closurePrepared I b fit H ref c neg ready room=
      let read:=loadPrepared H ref (record_space I b)
      let core:=closureCore H (global_large I b) dim read.value.zero read.value.labels (3*2^b)
        (loaded_zero_canonical I b fit H ref c neg ready) canonicalRoom (closure_data_margin I b c neg)
      ⟨core.result.value,core.result.heap,read.bitOperations+core.result.bitOperations+32*fee (globalWidth I b)⟩ := by
  have same:=closure_dimension_congr H (global_large I b) (loadPrepared H ref (record_space I b)).value.zero
    (loadPrepared H ref (record_space I b)).value.labels (3*2^b) _ _ (loaded_count I b H ref c neg ready)
    (loadedDimension I b H ref c neg ready) dim (loadedZeroValid I b fit H ref c neg ready)
    (loaded_zero_canonical I b fit H ref c neg ready) room canonicalRoom (by rw [loaded_count I b H ref c neg ready];exact closure_data_margin I b c neg) (closure_data_margin I b c neg)
  rw [closurePrepared.eq_def]
  dsimp only
  rw [same]

theorem closure_prepared_charge (n F C : Nat) (h : C≤1024*(n+1)^3*F) :
    44*F+C+32*F≤2048*(n+1)^3*F := by grind

theorem prepared_closure_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+closureNodes (loadPrepared H ref (record_space I b)).value.count.val<2^(globalWidth I b)) :
    let n:=(Bridge.vertices I).length
    let dim:=global_dimension I b n (canonical_size I)
    let out:=closurePrepared I b fit H ref c neg ready room
    MatrixRep out.heap out.value dim
      (NumericalBit.closure (globalWidth I b) (preparedView I c neg).matrices.zero (preparedView I c neg).labels).value ∧
    Extension H out.heap ∧ out.heap.next≤H.next+closureNodes n ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤H.allocatedWords+closureFootprint n ∧
    MatrixValid out.heap out.value dim (n*(3*2^b)) ∧
    out.bitOperations≤2048*(n+1)^3*fee (globalWidth I b) := by
  let n:=(Bridge.vertices I).length
  let dim:=global_dimension I b n (canonical_size I)
  let read:=loadPrepared H ref (record_space I b)
  let canonicalRoom : H.next+closureNodes n<2^(globalWidth I b):=by
    rw [loaded_count I b H ref c neg ready] at room;exact room
  let core:=closureCore H (global_large I b) dim read.value.zero read.value.labels (3*2^b)
    (loaded_zero_canonical I b fit H ref c neg ready) canonicalRoom (closure_data_margin I b c neg)
  have ranks:=loaded_ranks I b H ref c neg ready
  have labels:=label_view_rank_rep H read.value.labels dim (preparedView I c neg).labels
    (queryRankSpace I b c (preparedView I c neg)) ranks
  have sem:=closure_core_exact H (global_large I b) dim read.value.zero read.value.labels (3*2^b)
    (loaded_zero_canonical I b fit H ref c neg ready) canonicalRoom (closure_data_margin I b c neg) ranks.live
    (preparedView I c neg).matrices.zero (loaded_matrices I b H ref c neg ready).zero
  rw [labels] at sem
  have cap : core.result.heap.next<2^(globalWidth I b):=Nat.lt_of_le_of_lt core.next_le canonicalRoom
  have cost:=closure_prepared_charge n (fee (globalWidth I b)) core.result.bitOperations core.charged
  rw [closure_prepared_formula I b fit H ref c neg ready room dim canonicalRoom]
  dsimp only
  refine ⟨sem,core.extended,core.next_le,cap,core.words_le,core.bounded,?_⟩
  rw [load_prepared_cost]
  exact cost

end RankedStore
end Ohlc
