import WitnessIntegration.Zero
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Ohlc.WitnessIntegration
open Tropical Weighted Efficient Witness

def unit {n : Nat} (d : Source n) : Layer n :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => (d.pick true i j).map (fun (e,w) => ⟨i,j,1,w,.edge e⟩)))

theorem unit_cell {n : Nat} (d : Source n) (i j : Fin n) :
    (unit d)[i][j]=(d.pick true i j).map (fun (e,w) => ⟨i,j,1,w,.edge e⟩) := by simp [unit]

theorem unit_meta {n : Nat} (d : Source n) (i j : Fin n) (node : Node n (Ref n))
    (found : (unit d)[i][j]=some node) : node.start=i ∧ node.finish=j ∧ node.count=1 := by
  rw [unit_cell,Option.map_eq_some_iff] at found
  obtain ⟨⟨e,w⟩,_,eq⟩ := found
  subst node
  exact ⟨rfl,rfl,rfl⟩

theorem unit_good (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) (pool : Pool (Bridge.vertices I).length)
    (i j : Bridge.Index I) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length))
    (found : (unit d)[i][j]=some node) :
    Good I c pad neg (refPriority I) (pool.extend (unit d)).lookup (.inr (pool.layers.length,i,j)) node := by
  rw [unit_cell,Option.map_eq_some_iff] at found
  obtain ⟨⟨e,w⟩,picked,eq⟩ := found
  subst node
  exact (ok.legal true i j e w picked).2

theorem unit_matrix (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) (pool : Pool (Bridge.vertices I).length) :
    (install pool (unit d) 1).roots.matrix=tabulate (Bridge.adjacency I c pad neg 1) := by
  apply Vector.ext; intro i hi
  apply Vector.ext; intro j hj
  let a : Bridge.Index I := ⟨i,hi⟩
  let b : Bridge.Index I := ⟨j,hj⟩
  change entries (install pool (unit d) 1).roots.matrix a b=entries (tabulate (Bridge.adjacency I c pad neg 1)) a b
  rw [Roots.matrix,entries_tabulate,entries_tabulate]
  change rootWeight ((freshRoots pool.layers.length 1 (unit d)).cells[a][b])=_
  rw [fresh_roots_cell,unit_cell,Option.map_map]
  have numeric := ok.weight true a b
  change pickWeight (d.pick true a b)=_ at numeric
  cases picked : d.pick true a b <;>
    simpa only [picked,Option.map_none,Option.map_some,rootWeight,pickWeight,Function.comp_apply] using numeric

def core {n : Nat} (d : Source n) (t : Nat) : Witness.State n :=
  let pool := initial d
  let zero := zeroRoots pool.zero
  if t=0 then ⟨pool,zero⟩ else
    let u := install pool (unit d) 1
    let left := multiply u.pool zero u.roots
    let block := multiply left.pool left.roots zero
    power block.pool block.roots t

theorem core_correct (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) (t : Nat) :
    (core d t).pool.Good I c pad neg ∧ (core d t).roots.Valid I (core d t).pool := by
  let pool := initial d
  let zero := zeroRoots pool.zero
  have ig : pool.Good I c pad neg := initial_good I c pad neg d ok
  have zv : zero.Valid I pool := initial_roots I c pad neg d ok
  by_cases empty : t=0
  · rw [core,if_pos empty]; exact ⟨ig,zv⟩
  · let u := install pool (unit d) 1
    let left := multiply u.pool zero u.roots
    let block := multiply left.pool left.roots zero
    have ug : u.pool.Good I c pad neg := pool_extend_good I c pad neg pool ig _ (unit_good I c pad neg d ok pool)
    have uv : u.roots.Valid I u.pool := fresh_roots_valid I pool _ 1 (unit_meta d)
    have zu : zero.Valid I u.pool := roots_frame I pool _ zero zv
    have lg : left.pool.Good I c pad neg := multiply_good I c pad neg u.pool ug zero u.roots zu uv
    have lv : left.roots.Valid I left.pool := multiply_valid I u.pool zero u.roots
    have zl : zero.Valid I left.pool := multiply_roots_frame I u.pool zero u.roots zero zu
    have bg : block.pool.Good I c pad neg := multiply_good I c pad neg left.pool lg left.roots zero lv zl
    have bv : block.roots.Valid I block.pool := multiply_valid I left.pool left.roots zero
    rw [core,if_neg empty]
    exact power_correct I c pad neg block.pool block.roots bg bv t

theorem core_count {n : Nat} (d : Source n) (t : Nat) : (core d t).roots.count=t := by
  by_cases empty : t=0
  · subst t; rfl
  · rw [core,if_neg empty,power_count,multiply_count,multiply_count]
    simp [zeroRoots,install,freshRoots]

theorem core_matrix (I : Instance) (c : Component) (pad neg : Bool)
    (d : Source (Bridge.vertices I).length) (ok : Correct I c pad neg d) (t : Nat) :
    (core d t).roots.matrix=(Witness.query I c pad neg t).roots.matrix := by
  rw [query_matrix]
  by_cases empty : t=0
  · subst t
    rw [core,if_pos rfl,exactResourceMinimum,if_pos rfl]
    change (zeroRoots (zeroTable d)).matrix=_
    rw [zero_roots_eq I c pad neg d ok,zero_roots_matrix]
  · rw [core,if_neg empty,power_matrix,multiply_matrix,multiply_matrix,unit_matrix I c pad neg d ok]
    change (binaryPower (denseProduct (denseProduct (zeroRoots (zeroTable d)).matrix
      (tabulate (Bridge.adjacency I c pad neg 1))) (zeroRoots (zeroTable d)).matrix) t).matrix=_
    rw [zero_roots_eq I c pad neg d ok,zero_roots_matrix,exactResourceMinimum,if_neg empty]

theorem core_layers {n : Nat} (d : Source n) (t : Nat) :
    (core d t).pool.layers.length≤2*binaryDepth t+4 := by
  by_cases empty : t=0
  · subst t; rw [core,if_pos rfl]; simp [initial]
  · let pool := initial d
    let zero := zeroRoots pool.zero
    let u := install pool (unit d) 1
    let left := multiply u.pool zero u.roots
    let block := multiply left.pool left.roots zero
    have size : block.pool.layers.length=3 := by
      dsimp only [block,left]
      rw [multiply_layers,multiply_layers]
      rfl
    have bound := power_layer_bound block.pool block.roots t
    rw [size] at bound
    rw [core,if_neg empty]
    change (power block.pool block.roots t).pool.layers.length≤2*binaryDepth t+4
    omega

theorem core_slots {n : Nat} (d : Source n) (t : Nat) :
    (core d t).pool.nodeSlots≤(2*binaryDepth t+6)*n*n := by
  change 2*n*n+(core d t).pool.layers.length*n*n≤_
  have scaled := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n (core_layers d t))
  have eq : 2*binaryDepth t+6=2+(2*binaryDepth t+4) := by omega
  rw [eq,Nat.add_mul,Nat.add_mul]
  omega
end Ohlc.WitnessIntegration

