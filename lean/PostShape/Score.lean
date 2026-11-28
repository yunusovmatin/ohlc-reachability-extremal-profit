import PostShape.Nodes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical Preparation Arithmetic PowerStore RankedStore
open StoredPreparation MatrixStore WitnessCertificate CompleteVerifier

def budgetAtWidth {q : Nat} (w : Nat) (width : w=q) :
    Heap q → 12<2^q → Fields q → BitWork (Word q) :=
  RawFilter.atWidth w width (fun k => @readBudget k)

theorem budget_at_width_exact {q : Nat} (w : Nat) (width : w=q) :
    budgetAtWidth w width=(@readBudget q) := by
  subst w
  rfl

def numericalAtWidth {q n : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (dim : Dimension q n) →
    (a u labels x : Word q) → Fin n → Fin n →
    NumericalSafe H a u dim x.val → H.next+numericalNodes n x.val<2^q →
    labels.val<H.next → NumericalResult H large dim x.val :=
  RawFilter.atWidth w width (fun k => @numericalCore k n)

def numericalPreparedAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
      (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
    Action (globalWidth I b) Weight :=
  let read := preparedFieldsAt w width H ref (record_space I b)
  have re : read=loadPrepared H ref (record_space I b) :=
    congrArg (fun f=>f H ref (record_space I b)) (prepared_fields_at_exact w width)
  let quota := budgetAtWidth w width H (global_large I b) read.value
  have qe : quota=readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value := by
    change budgetAtWidth w width H (global_large I b) read.value=_
    rw [budget_at_width_exact,re]
  have dim : Dimension (globalWidth I b) read.value.count.val := by
    rw [re]
    exact loadedDimension I b H ref c neg ready
  have start : read.value.start.val<read.value.count.val := by
    rw [re]
    exact (loaded_facts I b H ref c neg ready).start_lt
  have finish : read.value.finish.val<read.value.count.val := by
    rw [re]
    exact (loaded_facts I b H ref c neg ready).finish_lt
  have isSafe (r : BitWork (Fields (globalWidth I b))) (he : r=loadPrepared H ref (record_space I b))
      (u : BitWork (Word (globalWidth I b)))
      (hu : u=readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value)
      (d : Dimension (globalWidth I b) r.value.count.val) :
      NumericalSafe H r.value.zero r.value.one d u.value.val := by
    subst r
    subst u
    exact loadedNumericalSafe I b fit H ref c neg ready
  let core := numericalAtWidth (n:=read.value.count.val) w width H (global_large I b) dim
    read.value.zero read.value.one read.value.labels quota.value
    ⟨read.value.start.val,start⟩ ⟨read.value.finish.val,finish⟩
    (isSafe read re quota qe dim)
    (by rw [re,qe]; exact room)
    (by rw [re]; exact (loaded_ranks I b H ref c neg ready).live)
  ⟨core.result.value,core.result.heap,read.bitOperations+quota.bitOperations+core.result.bitOperations+32*fee w⟩

theorem numerical_prepared_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg)
    (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
      (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
    numericalPreparedAt I b w width fit H ref c neg ready room=
      numericalPrepared I b fit H ref c neg ready room := by
  subst w
  rfl

def numericFrom (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool) (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    Action (globalWidth I b) Weight :=
  let ready : Prepared I b prep.heap prep.value c neg := by rw [origin]; exact prepare_rep I b fit c true neg
  numericalPreparedAt I b w width fit prep.heap prep.value c neg ready (by
    rw [loaded_count I b prep.heap prep.value c neg ready,loaded_budget_value I b prep.heap prep.value c neg ready]
    rw [origin]
    exact Nat.lt_of_le_of_lt (total_nodes_bound I b fit c neg (Weighted.budget I.params c)
      (Total.budget_le_quota I.params c)) (total_address_capacity I b))

theorem numeric_from_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (c : Component) (neg : Bool) (prep : Action (globalWidth I b) (Word (globalWidth I b)))
    (origin : prep=StoredPreparation.prepare I b fit c true neg) :
    numericFrom I b w width fit c neg prep origin=actualNumerical I b fit c neg := by
  subst prep
  unfold numericFrom actualNumerical
  dsimp only
  rw [numerical_prepared_at_exact]

/-- Run independent numerical recomputation with a fresh, charged preparation.
    Claimed root and node contents are absent from this function's inputs. -/
def scoreCached (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (w : Nat) (width : w=globalWidth I b) : BitWork Weight :=
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let prep := CanonicalProducer.prepareObservedGraph I b fit c true neg w width
  let out := numericFrom I b w width fit c neg prep
    (CanonicalProducer.prepare_observed_graph_exact I b fit c true neg w width)
  ⟨out.value,prep.bitOperations+out.bitOperations+8*fee w⟩

theorem score_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (w : Nat) (width : w=globalWidth I b) :
    scoreCached I b fit id w width=scoreWork I b fit id := by
  subst w
  unfold scoreCached scoreWork
  dsimp only
  rw [numeric_from_exact,CanonicalProducer.prepare_observed_graph_exact]
  rfl

end Ohlc.PostShape
