import WitnessDag.Order
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

structure WitnessOutput (n : Nat) where
 states : TenStore.Ten (State n)
 markedLo : Option (Winner n)
 markedHi : Option (Winner n)
 quotaLo : Option (Winner n)
 quotaHi : Option (Winner n)
 values : Scatter.Results

def buildWitnesses (I : Instance) : WitnessOutput (Bridge.vertices I).length:=
 let states:=tenQueries I
 let ml:=selectGroup I states markedLow
 let mh:=selectGroup I states markedHigh
 let ql:=selectGroup I states quotaLow
 let qh:=selectGroup I states quotaHigh
 ⟨states,ml,mh,ql,qh,⟨winnerValue ml,winnerValue mh,winnerValue ql,winnerValue qh,decide (winnerValue ql=.infinity)⟩⟩

theorem constructed_values (I : Instance) (b : Nat) (fit : Bit.InputFits I b) :
 (buildWitnesses I).values=(TenStore.evaluate I b fit).value := result_values_a3 I b fit

theorem ten_target_node_bound (I : Instance) :
 TenStore.sum (TenStore.map (fun state : State (Bridge.vertices I).length=>state.pool.nodeSlots) (buildWitnesses I).states)≤
 80*((Bridge.vertices I).length+1)^2*(Total.ceilLog2 (I.params.K+1)+1) := by
 have bound:=ten_queries_slot_bound I
 have square : (Bridge.vertices I).length*(Bridge.vertices I).length≤((Bridge.vertices I).length+1)^2:=by
  have h:=Nat.mul_le_mul (show (Bridge.vertices I).length≤(Bridge.vertices I).length+1 by omega)
   (show (Bridge.vertices I).length≤(Bridge.vertices I).length+1 by omega)
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using h
 have scaled:=Nat.mul_le_mul_right (Total.ceilLog2 (I.params.K+1)+1) (Nat.mul_le_mul_left 80 square)
 have form : 80*((Bridge.vertices I).length*(Bridge.vertices I).length)*(Total.ceilLog2 (I.params.K+1)+1)=
  80*(Bridge.vertices I).length*(Bridge.vertices I).length*(Total.ceilLog2 (I.params.K+1)+1):=by ac_rfl
 rw [form] at scaled
 exact Nat.le_trans bound scaled

theorem all_query_pools_checked (I : Instance) (k : Fin 10) :
 checkPool I (TenStore.componentAt k) true (TenStore.signAt k) (TenStore.get (buildWitnesses I).states k).pool=true := by
 change checkPool I (TenStore.componentAt k) true (TenStore.signAt k) (TenStore.get (tenQueries I) k).pool=true
 rw [ten_queries_at]
 exact query_checked I _ true _ _

/-- Closed semantic/node-count result. Deliberately has no binary-encoding,
 verifier bit-complexity or end-to-end construction-cost conjunct. -/
theorem shared_semantics_node_root (I : Instance) (b : Nat) (fit : Bit.InputFits I b) :
 let out:=buildWitnesses I
 out.values=(TenStore.evaluate I b fit).value ∧
 TenStore.sum (TenStore.map (fun state : State (Bridge.vertices I).length=>state.pool.nodeSlots) out.states)≤
  80*((Bridge.vertices I).length+1)^2*(Total.ceilLog2 (I.params.K+1)+1) ∧
 (∀k : Fin 10,checkPool I (TenStore.componentAt k) true (TenStore.signAt k) (TenStore.get out.states k).pool=true) ∧
 (∀k : Fin 10,∀key node,(TenStore.get out.states k).pool.lookup key=some node →
  ∃es w,expand (TenStore.get out.states k).pool.lookup (refPriority I key) key=some es ∧
  Walk I (Bridge.Legal I (TenStore.componentAt k) true) (Bridge.decode I node.start) es (Bridge.decode I node.finish) node.count w ∧
  node.gain=Bridge.sign (TenStore.signAt k) w) ∧
 (∀k : Fin 10,∀key node l r,(TenStore.get out.states k).pool.lookup key=some node → node.instruction=.join l r →
  Earlier l key (poolKeys (zeroRank I) (TenStore.get out.states k).pool) ∧
  Earlier r key (poolKeys (zeroRank I) (TenStore.get out.states k).pool)) := by
 refine ⟨constructed_values I b fit,ten_target_node_bound I,all_query_pools_checked I,?_,?_⟩
 · intro k key node found
   exact checked_pool_decoder I _ true _ _ (all_query_pools_checked I k) key node found
 · intro k key node l r found join
   exact checked_join_earlier I _ true _ _ (all_query_pools_checked I k) key node found l r join
end Ohlc.Witness
