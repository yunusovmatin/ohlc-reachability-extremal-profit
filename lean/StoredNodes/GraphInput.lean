import StoredNodes.Leaf
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 600000
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass
open CandidateArena StoredPreparation RankedStore MatrixStore
attribute [local irreducible] Bridge.vertices StoredPreparation.prepare RankedStore.orderPrepared

def shareOrder (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let ready : Prepared I b prep.heap prep.value c neg := by rw [origin]; exact prepare_rep I b fit c true neg
  orderPrepared I b prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready]
    rw [origin]
    exact actual_order_room I b fit c neg)

theorem share_order_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool)
    (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    shareOrder I b fit c neg prep origin=actualOrder I b fit c neg := by
  subst prep
  unfold shareOrder actualOrder
  rfl

structure GraphInput (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) where
  order : Action (globalWidth I b) (Word (globalWidth I b))
  ranks : Word (globalWidth I b)
  candidates : StoredPrepared I b fit c
  candles : Nat
  charge : Nat

def graphInput (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    GraphInput I b fit c :=
  let prep := StoredPreparation.prepare I b fit c true neg
  let lab := loadPrepared prep.heap prep.value (record_space I b)
  let sorted := shareOrder I b fit c neg prep rfl
  let cand := prepareStored I b fit c
  let data := VertexArena.readContext cand.state.heap (global_large I b) cand.packet.cache
  ⟨sorted,lab.value.labels,cand,data.value.parameters.count,
    prep.bitOperations+sorted.bitOperations+lab.bitOperations+cand.cost+data.bitOperations+128*fee (globalWidth I b)⟩

theorem graph_input_order (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (graphInput I b fit c neg).order=actualOrder I b fit c neg :=
  share_order_exact I b fit c neg _ rfl

theorem graph_input_candidates (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (graphInput I b fit c neg).candidates=prepareStored I b fit c := rfl

theorem graph_input_ranks (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (graphInput I b fit c neg).ranks=
      (loadPrepared (StoredPreparation.prepare I b fit c true neg).heap
        (StoredPreparation.prepare I b fit c true neg).value (record_space I b)).value.labels := rfl

theorem graph_input_count (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (graphInput I b fit c neg).candles=N I := by
  let cand := prepareStored I b fit c
  have info := (VertexArena.read_context_rep I cand.state.heap (global_large I b) cand.packet.cache _ cand.cache_rep).1
  exact congrArg (fun p => p.count) info

theorem graph_input_charge (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (graphInput I b fit c neg).charge=
      (StoredPreparation.prepare I b fit c true neg).bitOperations+(actualOrder I b fit c neg).bitOperations+
      (prepareStored I b fit c).cost+224*fee (globalWidth I b) := by
  unfold graphInput
  dsimp only
  rw [share_order_exact,load_prepared_cost,VertexArena.read_context_cost]
  omega

theorem candidate_ready (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (a : StoredPrepared I b fit c) : HeaderReady I b a.state.heap a.indexRef :=
  ⟨a.packet,a.index_rep,a.vertex_count,a.cache_rep,a.vertices_rep⟩

end Ohlc.StoredNodes

