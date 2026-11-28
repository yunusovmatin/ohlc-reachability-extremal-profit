import WitnessDag.Outputs
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def poolKeys {n : Nat} (r : Fin n→Nat) (pool : Pool n) : List (Ref n):=
 (rawOrder r).map Sum.inl ++ (List.range pool.layers.length).flatMap (fun s=>
  (List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>Sum.inr (s,i,j))))

theorem pool_keys_length {n : Nat} (r : Fin n→Nat) (pool : Pool n) : (poolKeys r pool).length=pool.nodeSlots := by
 have inner : ∀s : Nat,((List.finRange n).flatMap (fun i=>(List.finRange n).map (fun j=>Sum.inr (α:=ZeroKey n) (s,i,j)))).length=n*n:=by
  intro s
  exact (flat_length (List.finRange n) _ n (by intro _ _;simp)).trans (by simp)
 have outer:=flat_length (List.range pool.layers.length) (fun s=>(List.finRange n).flatMap
  (fun i=>(List.finRange n).map (fun j=>Sum.inr (α:=ZeroKey n) (s,i,j)))) (n*n) (by intro s _;exact inner s)
 simp only [poolKeys,List.length_append,List.length_map,raw_order_length,outer,List.length_range,Pool.nodeSlots,Nat.mul_assoc]

theorem pool_keys_cover {n : Nat} (r : Fin n→Nat) (pool : Pool n) (key : Ref n) (node : Node n (Ref n))
 (found : pool.lookup key=some node) : key∈poolKeys r pool := by
 cases key with
 | inl key=>exact List.mem_append_left _ (List.mem_map.mpr ⟨key,raw_order_all r key,rfl⟩)
 | inr key=>
  rcases key with ⟨s,i,j⟩
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨s,List.mem_range.mpr (lookup_stage_bound pool s i j node found),
   List.mem_flatMap.mpr ⟨i,fin_range_complete i,List.mem_map.mpr ⟨j,fin_range_complete j,rfl⟩⟩⟩

def checkPool (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) : Bool:=
 (poolKeys (zeroRank I) pool).all (fun key=>match pool.lookup key with
 | none=>true
 | some node=>checkNode I c pad neg (refPriority I) pool.lookup key node)

theorem check_pool_iff (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) :
 checkPool I c pad neg pool=true ↔ pool.Good I c pad neg := by
 rw [checkPool,List.all_eq_true]
 constructor
 · intro every key node found
   have h:=every key (pool_keys_cover (zeroRank I) pool key node found)
   rw [found] at h
   exact (check_node_iff I c pad neg _ _ _ _).mp h
 · intro good key _
   cases found : pool.lookup key with
   | none=>rfl
   | some node=>exact (check_node_iff I c pad neg _ _ _ _).mpr (good key node found)

theorem query_checked (I : Instance) (c : Component) (pad neg : Bool) (t : Nat) :
 checkPool I c pad neg (query I c pad neg t).pool=true :=
 (check_pool_iff I c pad neg _).mpr (query_correct I c pad neg t).1

theorem checked_pool_decoder (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (checked : checkPool I c pad neg pool=true) (key : Ref (Bridge.vertices I).length)
 (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) (found : pool.lookup key=some node) :
 ∃es w,expand pool.lookup (refPriority I key) key=some es ∧
 Walk I (Bridge.Legal I c pad) (Bridge.decode I node.start) es (Bridge.decode I node.finish) node.count w ∧
 node.gain=Bridge.sign neg w :=
 expansion_checked I c pad neg (refPriority I) pool.lookup ((check_pool_iff I c pad neg pool).mp checked)
  (refPriority I key) key node found (Nat.le_refl _)
end Ohlc.Witness
