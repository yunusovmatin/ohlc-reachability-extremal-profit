import PowerStore.InputBounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore
attribute [local irreducible] numericalCore

def numericalPrepared (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg)
 (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
 Action (globalWidth I b) Weight :=
 let read:=loadPrepared H ref (record_space I b)
 let quota:=readBudget H (global_large I b) read.value
 let dim:=loadedDimension I b H ref c neg ready
 let facts:=loaded_facts I b H ref c neg ready
 let core:=numericalCore H (global_large I b) dim read.value.zero read.value.one read.value.labels quota.value
  ⟨read.value.start.val,facts.start_lt⟩ ⟨read.value.finish.val,facts.finish_lt⟩
  (loadedNumericalSafe I b fit H ref c neg ready) room (loaded_ranks I b H ref c neg ready).live
 ⟨core.result.value,core.result.heap,read.bitOperations+quota.bitOperations+core.result.bitOperations+32*fee (globalWidth I b)⟩

theorem numerical_dimension_congr {q : Nat} (H : Heap q) (large : 12<2^q) (a u labels : Word q)
 (x start finish : Word q) (n m : Nat) (eq : n=m) (dn : Dimension q n) (dm : Dimension q m)
 (sn : start.val<n) (sm : start.val<m) (fn : finish.val<n) (fm : finish.val<m)
 (an : NumericalSafe H a u dn x.val) (am : NumericalSafe H a u dm x.val)
 (rn : H.next+numericalNodes n x.val<2^q) (rm : H.next+numericalNodes m x.val<2^q) (live : labels.val<H.next) :
 (numericalCore H large dn a u labels x ⟨start.val,sn⟩ ⟨finish.val,fn⟩ an rn live).result=
 (numericalCore H large dm a u labels x ⟨start.val,sm⟩ ⟨finish.val,fm⟩ am rm live).result := by
 subst m;rfl

def canonicalNumericalSafe (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg) :
 NumericalSafe H (loadPrepared H ref (record_space I b)).value.zero (loadPrepared H ref (record_space I b)).value.one
 (global_dimension I b (Bridge.vertices I).length (canonical_size I))
 (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val := by
 apply loaded_numerical_safe_canonical I b fit H ref c neg ready
 rw [loaded_budget_value I b H ref c neg ready]
 exact budget_le_quota I.params c

theorem canonical_start_fit (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
 (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
 (loadPrepared H ref (record_space I b)).value.start.val<(Bridge.vertices I).length := by
 have f:=(loaded_facts I b H ref c neg ready).start_lt
 rw [loaded_count I b H ref c neg ready] at f;exact f

theorem canonical_finish_fit (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
 (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
 (loadPrepared H ref (record_space I b)).value.finish.val<(Bridge.vertices I).length := by
 have f:=(loaded_facts I b H ref c neg ready).finish_lt
 rw [loaded_count I b H ref c neg ready] at f;exact f

theorem numerical_prepared_formula (I : Instance) (b : Nat) (fit : InputFits I b)
 (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
 (ready : Prepared I b H ref c neg)
 (room : H.next+numericalNodes (loadPrepared H ref (record_space I b)).value.count.val
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b))
 (canonicalRoom : H.next+numericalNodes (Bridge.vertices I).length
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val<2^(globalWidth I b)) :
 numericalPrepared I b fit H ref c neg ready room=
 let read:=loadPrepared H ref (record_space I b)
 let quota:=readBudget H (global_large I b) read.value
 let core:=numericalCore H (global_large I b) (global_dimension I b (Bridge.vertices I).length (canonical_size I))
  read.value.zero read.value.one read.value.labels quota.value
  ⟨read.value.start.val,canonical_start_fit I b H ref c neg ready⟩
  ⟨read.value.finish.val,canonical_finish_fit I b H ref c neg ready⟩
  (canonicalNumericalSafe I b fit H ref c neg ready) canonicalRoom (loaded_ranks I b H ref c neg ready).live
 ⟨core.result.value,core.result.heap,read.bitOperations+quota.bitOperations+core.result.bitOperations+32*fee (globalWidth I b)⟩ := by
 have eq:=numerical_dimension_congr H (global_large I b) _ _ _
  (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value
  (loadPrepared H ref (record_space I b)).value.start (loadPrepared H ref (record_space I b)).value.finish _ _
  (loaded_count I b H ref c neg ready) (loadedDimension I b H ref c neg ready)
  (global_dimension I b (Bridge.vertices I).length (canonical_size I))
  (loaded_facts I b H ref c neg ready).start_lt (canonical_start_fit I b H ref c neg ready)
  (loaded_facts I b H ref c neg ready).finish_lt (canonical_finish_fit I b H ref c neg ready)
  (loadedNumericalSafe I b fit H ref c neg ready) (canonicalNumericalSafe I b fit H ref c neg ready)
  room canonicalRoom (loaded_ranks I b H ref c neg ready).live
 rw [numericalPrepared.eq_def]
 dsimp only
 rw [eq]
end Ohlc.PowerStore
