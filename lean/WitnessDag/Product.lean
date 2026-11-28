import WitnessDag.ProductChoice
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def productLayer {n : Nat} (left right : Roots n) : Layer n:=
 Vector.ofFn (fun i=>Vector.ofFn (fun j=>(productPick left right i j).map
  (fun p=>⟨i,j,left.count+right.count,p.gain,.join p.left.reference p.right.reference⟩)))

theorem product_layer_cell {n : Nat} (left right : Roots n) (i j : Fin n) :
 (productLayer left right)[i][j]=(productPick left right i j).map
 (fun p=>⟨i,j,left.count+right.count,p.gain,.join p.left.reference p.right.reference⟩) := by simp [productLayer]

theorem product_layer_meta {n : Nat} (left right : Roots n) (i j : Fin n) (node : Node n (Ref n))
 (found : (productLayer left right)[i][j]=some node) : node.start=i ∧ node.finish=j ∧ node.count=left.count+right.count := by
 rw [product_layer_cell,Option.map_eq_some_iff] at found
 obtain ⟨p,_,eq⟩:=found
 subst node;exact ⟨rfl,rfl,rfl⟩

theorem product_layer_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (left right : Roots (Bridge.vertices I).length) (lv : left.Valid I pool) (rv : right.Valid I pool)
 (i j : Bridge.Index I) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length))
 (found : (productLayer left right)[i][j]=some node) :
 Good I c pad neg (refPriority I) (pool.extend (productLayer left right)).lookup (.inr (pool.layers.length,i,j)) node := by
 rw [product_layer_cell,Option.map_eq_some_iff] at found
 obtain ⟨p,picked,eq⟩:=found
 subst node
 have facts:=product_pick_facts left right i j p picked
 obtain ⟨a,ha,astart,afinish,acount,again⟩:=lv i p.middle p.left facts.1
 obtain ⟨b,hb,bstart,bfinish,bcount,bgain⟩:=rv p.middle j p.right facts.2.1
 have freshA:=pool_frame pool (productLayer left right) _ _ ha
 have freshB:=pool_frame pool (productLayer left right) _ _ hb
 simp only [Good,freshA,freshB]
 exact ⟨old_priority_less I pool _ _ ha i j,old_priority_less I pool _ _ hb i j,
  astart,afinish.trans bstart.symm,bfinish,by rw [acount,bcount],by rw [again,bgain];exact facts.2.2⟩

structure State (n : Nat) where
 pool : Pool n
 roots : Roots n

def multiply {n : Nat} (pool : Pool n) (left right : Roots n) : State n:=
 let layer:=productLayer left right
 ⟨pool.extend layer,freshRoots pool.layers.length (left.count+right.count) layer⟩

theorem multiply_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (pg : pool.Good I c pad neg) (left right : Roots (Bridge.vertices I).length)
 (lv : left.Valid I pool) (rv : right.Valid I pool) : (multiply pool left right).pool.Good I c pad neg := by
 exact pool_extend_good I c pad neg pool pg (productLayer left right) (product_layer_good I c pad neg pool left right lv rv)

theorem multiply_valid (I : Instance) (pool : Pool (Bridge.vertices I).length) (left right : Roots (Bridge.vertices I).length) :
 (multiply pool left right).roots.Valid I (multiply pool left right).pool := by
 exact fresh_roots_valid I pool (productLayer left right) (left.count+right.count) (product_layer_meta left right)

theorem multiply_frame {n : Nat} (pool : Pool n) (left right : Roots n) (key : Ref n) (node : Node n (Ref n))
 (found : pool.lookup key=some node) : (multiply pool left right).pool.lookup key=some node:=pool_frame pool _ _ _ found

theorem multiply_roots_frame (I : Instance) (pool : Pool (Bridge.vertices I).length)
 (left right old : Roots (Bridge.vertices I).length) (valid : old.Valid I pool) : old.Valid I (multiply pool left right).pool :=
 roots_frame I pool _ old valid

theorem multiply_matrix {n : Nat} (pool : Pool n) (left right : Roots n) :
 (multiply pool left right).roots.matrix=denseProduct left.matrix right.matrix := by
 apply Vector.ext;intro i hi
 apply Vector.ext;intro j hj
 let a : Fin n:=⟨i,hi⟩;let b : Fin n:=⟨j,hj⟩
 change entries (multiply pool left right).roots.matrix a b=entries (denseProduct left.matrix right.matrix) a b
 rw [Roots.matrix,entries_tabulate]
 change rootWeight ((freshRoots pool.layers.length (left.count+right.count) (productLayer left right)).cells[a][b])=_
 rw [fresh_roots_cell,product_layer_cell,Option.map_map]
 have numeric:=product_pick_numeric left right a b
 cases picked : productPick left right a b <;> simpa only [picked,Option.map_none,Option.map_some,rootWeight,productPickWeight,Function.comp_apply] using numeric

theorem multiply_count {n : Nat} (pool : Pool n) (left right : Roots n) :
 (multiply pool left right).roots.count=left.count+right.count := rfl

theorem multiply_layers {n : Nat} (pool : Pool n) (left right : Roots n) :
 (multiply pool left right).pool.layers.length=pool.layers.length+1 := by simp [multiply,Pool.extend]

def Pool.nodeSlots {n : Nat} (pool : Pool n) : Nat:=2*n*n+pool.layers.length*n*n

theorem multiply_node_slots {n : Nat} (pool : Pool n) (left right : Roots n) :
 (multiply pool left right).pool.nodeSlots=pool.nodeSlots+n*n := by
 rw [Pool.nodeSlots,multiply_layers,Pool.nodeSlots]
 simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc]
end Ohlc.Witness
