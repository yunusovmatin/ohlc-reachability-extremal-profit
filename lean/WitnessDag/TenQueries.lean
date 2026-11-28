import WitnessDag.Physical
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def tenQueries (I : Instance) : TenStore.Ten (State (Bridge.vertices I).length):=
 ⟨query I .markedLive true false (budget I.params .markedLive),
  query I .markedNonloss true false (budget I.params .markedNonloss),
  query I .markedLoss true false (budget I.params .markedLoss),
  query I .markedLive true true (budget I.params .markedLive),
  query I .markedNonloss true true (budget I.params .markedNonloss),
  query I .markedLoss true true (budget I.params .markedLoss),
  query I .quotaNonloss true false (budget I.params .quotaNonloss),
  query I .quotaLoss true false (budget I.params .quotaLoss),
  query I .quotaNonloss true true (budget I.params .quotaNonloss),
  query I .quotaLoss true true (budget I.params .quotaLoss)⟩

theorem ten_queries_at (I : Instance) (k : Fin 10) :
 TenStore.get (tenQueries I) k=query I (TenStore.componentAt k) true (TenStore.signAt k) (budget I.params (TenStore.componentAt k)) := by
 rcases k with ⟨k,h⟩
 have cases : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9:=by omega
 rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def cachedScalar (I : Instance) (states : TenStore.Ten (State (Bridge.vertices I).length)) (k : Fin 10) : Weight:=
 rootWeight (TenStore.get states k).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I (TenStore.componentAt k)]

theorem cached_scalar_value (I : Instance) (k : Fin 10) :
 cachedScalar I (tenQueries I) k=componentRaw I (TenStore.componentAt k) (TenStore.signAt k) := by
 rw [cachedScalar,ten_queries_at,componentRaw,Roots.matrix,entries_tabulate]

structure Winner (n : Nat) where
 index : Fin 10
 reference : Ref n
 signedGain : Int
 profit : Int
 deriving DecidableEq

def selectGroup (I : Instance) (states : TenStore.Ten (State (Bridge.vertices I).length)) (ids : List (Fin 10)) :
 Option (Winner (Bridge.vertices I).length):=
 match select (cachedScalar I states) ids with
 | none=>none
 | some (k,w)=>match (TenStore.get states k).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I (TenStore.componentAt k)] with
   | none=>none
   | some r=>some ⟨k,r.reference,w,Bridge.sign (TenStore.signAt k) w⟩

def markedLow : List (Fin 10):=[0,1,2]
def markedHigh : List (Fin 10):=[3,4,5]
def quotaLow : List (Fin 10):=[6,7]
def quotaHigh : List (Fin 10):=[8,9]

def winnerValue {n : Nat} : Option (Winner n)→Weight
 | none=>.infinity
 | some r=>.finite r.profit

theorem group_uniform (ids : List (Fin 10)) (neg : Bool) (uniform : ∀k∈ids,TenStore.signAt k=neg)
 (I : Instance) (states : TenStore.Ten (State (Bridge.vertices I).length)) :
 winnerValue (selectGroup I states ids)=if neg then negate (aggregate ids (cachedScalar I states)) else aggregate ids (cachedScalar I states) := by
 have numerical:=select_weight (cachedScalar I states) ids
 cases picked : select (cachedScalar I states) ids with
 | none=>
  have absent : aggregate ids (cachedScalar I states)=.infinity:=by simpa only [picked,pickWeight] using numerical.symm
  rw [selectGroup,picked,winnerValue,absent]
  cases neg <;> rfl
 | some p=>
  rcases p with ⟨k,w⟩
  have facts:=select_member (cachedScalar I states) ids k w picked
  have flag:=uniform k facts.1
  have finite : aggregate ids (cachedScalar I states)=.finite w:=by simpa only [picked,pickWeight] using numerical.symm
  have value:=facts.2
  unfold cachedScalar at value
  cases found : (TenStore.get states k).roots.cells[(Bridge.sourceIndex I).val][(Bridge.terminalIndex I (TenStore.componentAt k)).val] with
  | none=>simp only [Fin.getElem_fin,found,rootWeight] at value;contradiction
  | some root=>
   cases neg <;> simp [selectGroup,picked,Fin.getElem_fin,found,winnerValue,flag,finite,Bridge.sign,negate]

def resultValues (I : Instance) (states : TenStore.Ten (State (Bridge.vertices I).length)) : Scatter.Results:=
 let ml:=winnerValue (selectGroup I states markedLow)
 let mh:=winnerValue (selectGroup I states markedHigh)
 let ql:=winnerValue (selectGroup I states quotaLow)
 let qh:=winnerValue (selectGroup I states quotaHigh)
 ⟨ml,mh,ql,qh,decide (ql=.infinity)⟩

theorem ten_queries_slot_bound (I : Instance) :
 TenStore.sum (TenStore.map (fun state : State (Bridge.vertices I).length=>state.pool.nodeSlots) (tenQueries I))≤
 80*(Bridge.vertices I).length*(Bridge.vertices I).length*(Total.ceilLog2 (I.params.K+1)+1) := by
 have each : ∀k,TenStore.get (TenStore.map (fun state : State (Bridge.vertices I).length=>state.pool.nodeSlots) (tenQueries I)) k≤
  8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+8*(Bridge.vertices I).length*(Bridge.vertices I).length:=by
  intro k
  rw [TenStore.get_map,ten_queries_at]
  exact query_quota_node_bound I _ true _ _ (by cases TenStore.componentAt k <;> simp [budget])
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
end Ohlc.Witness
