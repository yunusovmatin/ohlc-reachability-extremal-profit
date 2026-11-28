import WitnessDag.Power
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def query (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) : State (Bridge.vertices I).length:=
 let initial:=initialPool I c pad neg
 let zero:=zeroRoots initial.zero
 if t=0 then ⟨initial,zero⟩ else
  let unit:=installUnit I c pad neg initial
  let left:=multiply unit.pool zero unit.roots
  let block:=multiply left.pool left.roots zero
  power block.pool block.roots t

theorem query_correct (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 (query I c pad neg t).pool.Good I c pad neg ∧ (query I c pad neg t).roots.Valid I (query I c pad neg t).pool := by
 let initial:=initialPool I c pad neg
 let zero:=zeroRoots initial.zero
 have ig : initial.Good I c pad neg:=initial_pool_good I c pad neg
 have zv : zero.Valid I initial:=zero_roots_valid I c pad neg
 by_cases empty : t=0
 · rw [query,if_pos empty];exact ⟨ig,zv⟩
 · let unit:=installUnit I c pad neg initial
   let left:=multiply unit.pool zero unit.roots
   let block:=multiply left.pool left.roots zero
   have ug : unit.pool.Good I c pad neg:=unit_install_good I c pad neg initial ig
   have uv : unit.roots.Valid I unit.pool:=unit_install_valid I c pad neg initial
   have zu : zero.Valid I unit.pool:=roots_frame I initial _ zero zv
   have lg : left.pool.Good I c pad neg:=multiply_good I c pad neg unit.pool ug zero unit.roots zu uv
   have lv : left.roots.Valid I left.pool:=multiply_valid I unit.pool zero unit.roots
   have zl : zero.Valid I left.pool:=multiply_roots_frame I unit.pool zero unit.roots zero zu
   have bg : block.pool.Good I c pad neg:=multiply_good I c pad neg left.pool lg left.roots zero lv zl
   have bv : block.roots.Valid I block.pool:=multiply_valid I left.pool left.roots zero
   rw [query,if_neg empty]
   exact power_correct I c pad neg block.pool block.roots bg bv t

theorem query_count (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 (query I c pad neg t).roots.count=t := by
 by_cases empty : t=0
 · subst t;rw [query,if_pos rfl];rfl
 · rw [query,if_neg empty,power_count,multiply_count,multiply_count]
   simp [zeroRoots,installUnit,install,freshRoots]

theorem query_matrix (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 (query I c pad neg t).roots.matrix=
 exactResourceMinimum (zeroZ I c pad neg) (tabulate (Bridge.adjacency I c pad neg 1)) t := by
 by_cases empty : t=0
 · subst t;rw [query,if_pos rfl,exactResourceMinimum,if_pos rfl]
   exact zero_roots_matrix I c pad neg
 · rw [query,if_neg empty,power_matrix,multiply_matrix,multiply_matrix,unit_install_matrix]
   change (binaryPower (denseProduct (denseProduct (zeroRoots (buildZero I c pad neg)).matrix
    (tabulate (Bridge.adjacency I c pad neg 1))) (zeroRoots (buildZero I c pad neg)).matrix) t).matrix=_
   rw [zero_roots_matrix,exactResourceMinimum,if_neg empty]

theorem query_optimum (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 entries (query I c pad neg t).roots.matrix=Bridge.optimum I c pad neg t := by
 rw [query_matrix,zero_matches_preserved_closure,Efficient.zero_array_agrees]
 by_cases empty : t=0
 · subst t;simp [exactResourceMinimum,Bridge.optimum,entries_tabulate]
 · simp only [exactResourceMinimum,if_neg empty,binary_power_correct,entries_product,entries_tabulate,
    Bridge.optimum,Bridge.block,Bridge.unit]

theorem query_layer_bound (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 (query I c pad neg t).pool.layers.length≤2*binaryDepth t+4 := by
 by_cases empty : t=0
 · subst t;rw [query,if_pos rfl];simp [initialPool]
 · let initial:=initialPool I c pad neg
   let zero:=zeroRoots initial.zero
   let unit:=installUnit I c pad neg initial
   let left:=multiply unit.pool zero unit.roots
   let block:=multiply left.pool left.roots zero
   have size : block.pool.layers.length=3:=by
    dsimp only [block,left]
    rw [multiply_layers,multiply_layers]
    simp [unit,installUnit,install,Pool.extend,initial,initialPool]
   have bound:=power_layer_bound block.pool block.roots t
   rw [size] at bound
   rw [query,if_neg empty]
   change (power block.pool block.roots t).pool.layers.length≤2*binaryDepth t+4
   omega

theorem query_node_bound (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 (query I c pad neg t).pool.nodeSlots≤(2*binaryDepth t+6)*(Bridge.vertices I).length*(Bridge.vertices I).length := by
 have scaled:=Nat.mul_le_mul_right (Bridge.vertices I).length
  (Nat.mul_le_mul_right (Bridge.vertices I).length (query_layer_bound I c pad neg t))
 dsimp only [Pool.nodeSlots]
 have h : (2*binaryDepth t+6)*(Bridge.vertices I).length*(Bridge.vertices I).length=
  2*(Bridge.vertices I).length*(Bridge.vertices I).length+(2*binaryDepth t+4)*(Bridge.vertices I).length*(Bridge.vertices I).length:=by
  have eq : 2*binaryDepth t+6=2+(2*binaryDepth t+4):=by omega
  rw [eq,Nat.add_mul,Nat.add_mul]
 rw [h];omega
end Ohlc.Witness
