import PostShape.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Preparation StoredNodes StoredPreparation RankedStore MatrixStore CandidateArena

def preparedFieldsAt {q : Nat} (w : Nat) (same : w=q) :
    Heap q → Word q → 14<2^q → BitWork (Fields q) :=
  RawFilter.atWidth w same (fun k => @loadPrepared k)

theorem prepared_fields_at_exact {q : Nat} (w : Nat) (same : w=q) :
    preparedFieldsAt w same=(@loadPrepared q) := by
  subst w
  rfl

def orderAtWidth {q n : Nat} (w : Nat) (same : w=q) :
    (H : Heap q) → (large : 12<2^q) → (dim : Dimension q n) → Word q →
    H.next+n+n^2<2^q → IndexResult H large dim n (n+n^2) (320*(n+1)^2) :=
  RawFilter.atWidth w same (fun k => @order k n)

def orderPreparedAt (I : Instance) (b w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg)
    (room : H.next+(loadPrepared H ref (record_space I b)).value.count.val+
      (loadPrepared H ref (record_space I b)).value.count.val^2<2^(globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let read := preparedFieldsAt w same H ref (record_space I b)
  have eq : read=loadPrepared H ref (record_space I b) :=
    congrArg (fun f => f H ref (record_space I b)) (prepared_fields_at_exact w same)
  have dim : Dimension (globalWidth I b) read.value.count.val := by
    rw [eq]
    exact loadedDimension I b H ref c neg ready
  let sorted := orderAtWidth (n:=read.value.count.val) w same H (global_large I b)
    dim read.value.labels (by rw [eq]; exact room)
  ⟨sorted.result.value,sorted.result.heap,read.bitOperations+sorted.result.bitOperations+32*fee w⟩

theorem order_prepared_at_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg)
    (room : H.next+(loadPrepared H ref (record_space I b)).value.count.val+
      (loadPrepared H ref (record_space I b)).value.count.val^2<2^(globalWidth I b)) :
    orderPreparedAt I b w same H ref c neg ready room=orderPrepared I b H ref c neg ready room := by
  subst w
  rfl

def shareOrderAt (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let ready : Prepared I b prep.heap prep.value c neg := by rw [origin]; exact prepare_rep I b fit c true neg
  orderPreparedAt I b w same prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready,origin]
    exact actual_order_room I b fit c neg)

theorem share_order_at_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    shareOrderAt I b w same fit c neg prep origin=shareOrder I b fit c neg prep origin := by
  unfold shareOrderAt shareOrder
  dsimp only
  rw [order_prepared_at_exact]

def graphInputWith (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg)
    (cand : StoredPrepared I b fit c) : GraphInput I b fit c :=
  let lab := preparedFieldsAt w same prep.heap prep.value (record_space I b)
  let sorted := shareOrderAt I b w same fit c neg prep origin
  let data := ChargedProducer.contextAt I b w same cand.state.heap cand.packet.cache
  ⟨sorted,lab.value.labels,cand,data.value.parameters.count,
    prep.bitOperations+sorted.bitOperations+lab.bitOperations+cand.cost+data.bitOperations+128*fee w⟩

theorem graph_input_with_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg)
    (cand : StoredPrepared I b fit c) (ce : cand=prepareStored I b fit c) :
    graphInputWith I b w same fit c neg prep origin cand=graphInput I b fit c neg := by
  subst prep
  subst cand
  subst w
  unfold graphInputWith graphInput
  dsimp only
  rw [share_order_at_exact]
  rfl

/-- Rebuild the two original graph objects using the measured producer.
    Their separate allocations remain charged in the inherited node counter. -/
def graphInputAt (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool) : GraphInput I b fit c :=
  graphInputWith I b w same fit c neg
    (CanonicalProducer.prepareObservedGraph I b fit c true neg w same)
    (CanonicalProducer.prepare_observed_graph_exact I b fit c true neg w same)
    (CanonicalProducer.prepareObserved I b fit c w same)

theorem graph_input_at_exact (I : Instance) (b w : Nat) (same : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool) : graphInputAt I b w same fit c neg=graphInput I b fit c neg :=
  graph_input_with_exact I b w same fit c neg _ _ _
    (CanonicalProducer.prepare_observed_exact I b fit c w same)

end Ohlc.PostShape
