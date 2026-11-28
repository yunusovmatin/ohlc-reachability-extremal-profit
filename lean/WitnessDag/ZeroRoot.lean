import WitnessDag.ZeroSchedule
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem zero_matches_preserved_closure (I : Instance) (c : Component) (pad neg : Bool) :
 zeroZ I c pad neg=Efficient.zero I c pad neg := rfl

/-- The mandatory compact zero-closure witness gate. This is not the binary-power
 or ten-query witness theorem. Every table is computed from the actual instance. -/
theorem compact_zero_witness_root (I : Instance) (c : Component) (pad neg : Bool) :
 let table:=buildZero I c pad neg
 let order:=schedule (zeroRank I) table
 order.length≤2*(Bridge.vertices I).length*(Bridge.vertices I).length ∧
 (∀key,key∈order ↔ ∃node,table.lookup key=some node) ∧
 (∀key node,table.lookup key=some node →
  checkNode I c pad neg (keyPriority (zeroRank I)) table.lookup key node=true ∧
  Bridge.Reach I c pad neg (Bridge.decode I node.start) (Bridge.decode I node.finish) node.count node.gain) ∧
 (∀key node l r,table.lookup key=some node → node.instruction=.join l r →
  Earlier l key order ∧ Earlier r key order) ∧
 (∀i j w,entries (Efficient.zero I c pad neg) i j=.finite w →
  ∃node,table.lookup (pathKey i j)=some node ∧ node.count=0 ∧ node.gain=w ∧
   Bridge.Reach I c pad neg (Bridge.decode I i) (Bridge.decode I j) 0 w) ∧
 (∀i j,table.lookup (pathKey i j)=none ↔ entries (Efficient.zero I c pad neg) i j=.infinity) := by
 refine ⟨schedule_bound _ _,schedule_mem _ _,?_,?_,?_,?_⟩
 · intro key node found
   exact ⟨zero_nodes_checked I c pad neg key node found,zero_nodes_graph_walk I c pad neg key node found⟩
 · intro key node l r found join
   exact zero_join_earlier I c pad neg key node found l r join
 · intro i j w finite
   exact finite_zero_graph_witness I c pad neg i j w finite
 · intro i j
   exact path_none I c pad neg i j
end Ohlc.Witness
