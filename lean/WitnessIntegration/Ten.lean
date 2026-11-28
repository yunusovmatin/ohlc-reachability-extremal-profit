import WitnessIntegration.Query
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.WitnessIntegration
open Tropical Weighted Efficient Witness Bit

def tenQueries (I : Instance) (b : Nat) (fit : InputFits I b) : TenStore.Ten (Query (Bridge.vertices I).length):=
 ⟨runQuery I b fit .markedLive true false (budget I.params .markedLive),
  runQuery I b fit .markedNonloss true false (budget I.params .markedNonloss),
  runQuery I b fit .markedLoss true false (budget I.params .markedLoss),
  runQuery I b fit .markedLive true true (budget I.params .markedLive),
  runQuery I b fit .markedNonloss true true (budget I.params .markedNonloss),
  runQuery I b fit .markedLoss true true (budget I.params .markedLoss),
  runQuery I b fit .quotaNonloss true false (budget I.params .quotaNonloss),
  runQuery I b fit .quotaLoss true false (budget I.params .quotaLoss),
  runQuery I b fit .quotaNonloss true true (budget I.params .quotaNonloss),
  runQuery I b fit .quotaLoss true true (budget I.params .quotaLoss)⟩

theorem ten_queries_at (I : Instance) (b : Nat) (fit : InputFits I b) (k : Fin 10) :
 TenStore.get (tenQueries I b fit) k=runQuery I b fit (TenStore.componentAt k) true (TenStore.signAt k) (budget I.params (TenStore.componentAt k)) := by
 rcases k with ⟨k,h⟩
 have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9:=by omega
 rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def cachedScalar {n : Nat} (states : TenStore.Ten (Query n)) (k : Fin 10) : Weight :=
  rootWeight (TenStore.get states k).terminal

theorem cached_scalar_value (I : Instance) (b : Nat) (fit : InputFits I b) (k : Fin 10) :
    cachedScalar (tenQueries I b fit) k=componentRaw I (TenStore.componentAt k) (TenStore.signAt k) := by
  unfold cachedScalar
  rw [ten_queries_at]
  exact run_query_raw I b fit _ _

def selectGroup {n : Nat} (states : TenStore.Ten (Query n)) (ids : List (Fin 10)) : Option (Winner n) :=
  match select (fun k => cachedScalar states k) ids with
  | none => none
  | some (k,w) => (TenStore.get states k).terminal.map
    (fun r => ⟨k,r.reference,w,Bridge.sign (TenStore.signAt k) w⟩)

theorem group_uniform (ids : List (Fin 10)) (neg : Bool) (uniform : ∀k∈ids,TenStore.signAt k=neg)
 {n : Nat} (states : TenStore.Ten (Query n)) :
 winnerValue (selectGroup states ids)=if neg then negate (aggregate ids (cachedScalar states)) else aggregate ids (cachedScalar states) := by
 have numerical:=select_weight (cachedScalar states) ids
 cases picked : select (cachedScalar states) ids with
 | none=>
  have absent : aggregate ids (cachedScalar states)=.infinity:=by simpa only [picked,pickWeight] using numerical.symm
  rw [selectGroup,picked,winnerValue,absent]
  cases neg <;> rfl
 | some p=>
  rcases p with ⟨k,w⟩
  have facts:=select_member (cachedScalar states) ids k w picked
  have flag:=uniform k facts.1
  have finite : aggregate ids (cachedScalar states)=.finite w:=by simpa only [picked,pickWeight] using numerical.symm
  have value:=facts.2
  unfold cachedScalar at value
  cases found : (TenStore.get states k).terminal with
  | none=>simp only [found,rootWeight] at value;contradiction
  | some root=>
   cases neg <;> simp [selectGroup,picked,found,Option.map_some,winnerValue,flag,finite,Bridge.sign,negate]

def resultValues {n : Nat} (states : TenStore.Ten (Query n)) : Scatter.Results:=
 let ml:=winnerValue (selectGroup states markedLow)
 let mh:=winnerValue (selectGroup states markedHigh)
 let ql:=winnerValue (selectGroup states quotaLow)
 let qh:=winnerValue (selectGroup states quotaHigh)
 ⟨ml,mh,ql,qh,decide (ql=.infinity)⟩

theorem ten_queries_slot_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
 TenStore.sum (TenStore.map (fun q : Query (Bridge.vertices I).length=>q.state.pool.nodeSlots) (tenQueries I b fit))≤
 80*(Bridge.vertices I).length*(Bridge.vertices I).length*(Total.ceilLog2 (I.params.K+1)+1) := by
 have each : ∀k,TenStore.get (TenStore.map (fun q : Query (Bridge.vertices I).length=>q.state.pool.nodeSlots) (tenQueries I b fit)) k≤
  8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+8*(Bridge.vertices I).length*(Bridge.vertices I).length:=by
  intro k
  rw [TenStore.get_map,ten_queries_at]
  exact run_query_quota_slots I b fit _ true _ _ (by cases TenStore.componentAt k <;> simp [budget])
 have total:=TenStore.sum_bound _ _ each
 have eq : 10*(8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+8*(Bridge.vertices I).length*(Bridge.vertices I).length)=
  80*(Bridge.vertices I).length*(Bridge.vertices I).length*(Total.ceilLog2 (I.params.K+1)+1):=by
  simp only [Nat.mul_add,Nat.mul_one]
  have a : 10*(8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1))=
   80*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1):=by
   calc
    _=(10*8)*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1):=by ac_rfl
    _=_:=rfl
  have b : 10*(8*(Bridge.vertices I).length*(Bridge.vertices I).length)=80*(Bridge.vertices I).length*(Bridge.vertices I).length:=by
   calc
    _=(10*8)*(Bridge.vertices I).length*(Bridge.vertices I).length:=by ac_rfl
    _=_:=rfl
  rw [a,b]
 rw [eq] at total;exact total
end Ohlc.WitnessIntegration
