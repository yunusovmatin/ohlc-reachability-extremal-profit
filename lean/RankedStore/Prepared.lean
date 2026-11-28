import RankedStore.Order

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

def preparedView (I : Instance) (c : Component) (neg : Bool) : PreparedQuery I c:=
  GraphBit.queryValue I (buildCache I).value c true neg (Bridge.vertices I) rfl

def Prepared (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) : Prop:=
  RepresentsQuery I b c true neg H ref (queryPreparation I (buildCache I).value c true neg).value

theorem prepared_view_exact (I : Instance) (c : Component) (neg : Bool) :
    preparedView I c neg=(queryPreparation I (buildCache I).value c true neg).value:=canonical_query I c true neg

theorem prepared_canonical (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
    RepresentsQuery I b c true neg H ref (preparedView I c neg) := by
  rw [prepared_view_exact];exact ready

theorem loaded_count (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
    (loadPrepared H ref (record_space I b)).value.count.val=(Bridge.vertices I).length := by
  obtain ⟨f,node,vs,count,rest⟩:=prepared_canonical I b H ref c neg ready
  rw [load_prepared_exact H ref (record_space I b) f node]
  exact count

theorem loaded_ranks (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
    RankRep H (loadPrepared H ref (record_space I b)).value.labels (preparedView I c neg).labels.toList
      (queryRankSpace I b c (preparedView I c neg)) 4 := by
  obtain ⟨f,node,vs,count,mat,ranks,rest⟩:=prepared_canonical I b H ref c neg ready
  rw [load_prepared_exact H ref (record_space I b) f node]
  exact ranks

def loadedDimension (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
    Dimension (globalWidth I b) (loadPrepared H ref (record_space I b)).value.count.val := by
  rw [loaded_count I b H ref c neg ready]
  exact global_dimension I b (Bridge.vertices I).length (canonical_size I)

def orderPrepared (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg)
    (room : H.next+(loadPrepared H ref (record_space I b)).value.count.val+
      (loadPrepared H ref (record_space I b)).value.count.val^2<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)):=
  let read:=loadPrepared H ref (record_space I b)
  let sorted:=order H (global_large I b) (loadedDimension I b H ref c neg ready) read.value.labels room
  ⟨sorted.result.value,sorted.result.heap,read.bitOperations+sorted.result.bitOperations+32*fee (globalWidth I b)⟩

theorem order_prepared_formula (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg)
    (room : H.next+(loadPrepared H ref (record_space I b)).value.count.val+
      (loadPrepared H ref (record_space I b)).value.count.val^2<2^(globalWidth I b))
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (canonicalRoom : H.next+(Bridge.vertices I).length+(Bridge.vertices I).length^2<2^(globalWidth I b)) :
    orderPrepared I b H ref c neg ready room=
      let read:=loadPrepared H ref (record_space I b)
      let sorted:=order H (global_large I b) dim read.value.labels canonicalRoom
      ⟨sorted.result.value,sorted.result.heap,read.bitOperations+sorted.result.bitOperations+32*fee (globalWidth I b)⟩ := by
  have same:=order_dimension_congr H (global_large I b) (loadPrepared H ref (record_space I b)).value.labels
    _ _ (loaded_count I b H ref c neg ready) (loadedDimension I b H ref c neg ready) dim room canonicalRoom
  rw [orderPrepared.eq_def]
  dsimp only
  rw [same]

end RankedStore
end Ohlc
