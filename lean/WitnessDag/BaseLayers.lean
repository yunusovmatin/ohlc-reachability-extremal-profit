import WitnessDag.Product
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.Witness
open Tropical Weighted Efficient

def install {n : Nat} (pool : Pool n) (layer : Layer n) (count : Nat) : State n:=
 ⟨pool.extend layer,freshRoots pool.layers.length count layer⟩

def unitLayer (I : Instance) (c : Component) (pad neg : Bool) : Layer (Bridge.vertices I).length:=
 Vector.ofFn (fun i=>Vector.ofFn (fun j=>(edgeChoice I c pad neg 1 i j).map (fun p=>⟨i,j,1,p.2,.edge p.1⟩)))

theorem unit_layer_cell (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) :
 (unitLayer I c pad neg)[i][j]=(edgeChoice I c pad neg 1 i j).map (fun p=>⟨i,j,1,p.2,.edge p.1⟩) := by simp [unitLayer]

theorem unit_layer_meta (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I)
 (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) (found : (unitLayer I c pad neg)[i][j]=some node) :
 node.start=i ∧ node.finish=j ∧ node.count=1 := by
 rw [unit_layer_cell,Option.map_eq_some_iff] at found
 obtain ⟨p,_,eq⟩:=found;subst node;exact ⟨rfl,rfl,rfl⟩

theorem unit_layer_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (i j : Bridge.Index I) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length))
 (found : (unitLayer I c pad neg)[i][j]=some node) :
 Good I c pad neg (refPriority I) (pool.extend (unitLayer I c pad neg)).lookup (.inr (pool.layers.length,i,j)) node := by
 rw [unit_layer_cell,Option.map_eq_some_iff] at found
 obtain ⟨⟨e,w⟩,picked,eq⟩:=found
 subst node
 exact (edge_choice_legal I c pad neg 1 i j e w picked).2

def installUnit (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) : State (Bridge.vertices I).length:=
 install pool (unitLayer I c pad neg) 1

theorem unit_install_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (good : pool.Good I c pad neg) : (installUnit I c pad neg pool).pool.Good I c pad neg :=
 pool_extend_good I c pad neg pool good _ (unit_layer_good I c pad neg pool)

theorem unit_install_valid (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) :
 (installUnit I c pad neg pool).roots.Valid I (installUnit I c pad neg pool).pool :=
 fresh_roots_valid I pool _ 1 (unit_layer_meta I c pad neg)

theorem unit_install_matrix (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length) :
 (installUnit I c pad neg pool).roots.matrix=tabulate (Bridge.adjacency I c pad neg 1) := by
 apply Vector.ext;intro i hi
 apply Vector.ext;intro j hj
 let a : Bridge.Index I:=⟨i,hi⟩;let b : Bridge.Index I:=⟨j,hj⟩
 change entries (installUnit I c pad neg pool).roots.matrix a b=entries (tabulate (Bridge.adjacency I c pad neg 1)) a b
 rw [Roots.matrix,entries_tabulate,entries_tabulate]
 change rootWeight ((freshRoots pool.layers.length 1 (unitLayer I c pad neg)).cells[a][b])=_
 rw [fresh_roots_cell,unit_layer_cell,Option.map_map]
 have numeric:=edge_choice_value I c pad neg 1 a b
 cases picked : edgeChoice I c pad neg 1 a b <;> simpa only [picked,Option.map_none,Option.map_some,rootWeight,pickWeight,Function.comp_apply] using numeric

def identityLayer (n : Nat) : Layer n:=
 Vector.ofFn (fun i=>Vector.ofFn (fun j=>if i=j then some ⟨i,j,0,0,.empty⟩ else none))

theorem identity_layer_cell {n : Nat} (i j : Fin n) :
 (identityLayer n)[i][j]=if i=j then some ⟨i,j,0,0,.empty⟩ else none := by simp [identityLayer]

theorem identity_layer_meta {n : Nat} (i j : Fin n) (node : Node n (Ref n)) (found : (identityLayer n)[i][j]=some node) :
 node.start=i ∧ node.finish=j ∧ node.count=0 := by
 rw [identity_layer_cell] at found
 split at found
 · cases found;exact ⟨rfl,rfl,rfl⟩
 · contradiction

theorem identity_layer_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (i j : Bridge.Index I) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length))
 (found : (identityLayer (Bridge.vertices I).length)[i][j]=some node) :
 Good I c pad neg (refPriority I) (pool.extend (identityLayer (Bridge.vertices I).length)).lookup (.inr (pool.layers.length,i,j)) node := by
 rw [identity_layer_cell] at found
 split at found
 · rename_i same
   cases found
   exact ⟨same,rfl,rfl⟩
 · contradiction

def installIdentity {n : Nat} (pool : Pool n) : State n:=install pool (identityLayer n) 0

theorem identity_install_good (I : Instance) (c : Component) (pad neg : Bool) (pool : Pool (Bridge.vertices I).length)
 (good : pool.Good I c pad neg) : (installIdentity pool).pool.Good I c pad neg :=
 pool_extend_good I c pad neg pool good _ (identity_layer_good I c pad neg pool)

theorem identity_install_valid (I : Instance) (pool : Pool (Bridge.vertices I).length) :
 (installIdentity pool).roots.Valid I (installIdentity pool).pool :=
 fresh_roots_valid I pool _ 0 identity_layer_meta

theorem identity_install_matrix {n : Nat} (pool : Pool n) : (installIdentity pool).roots.matrix=denseIdentity n := by
 apply Vector.ext;intro i hi
 apply Vector.ext;intro j hj
 let a : Fin n:=⟨i,hi⟩;let b : Fin n:=⟨j,hj⟩
 change entries (installIdentity pool).roots.matrix a b=entries (denseIdentity n) a b
 rw [denseIdentity,entries_tabulate]
 rw [Roots.matrix,entries_tabulate]
 change rootWeight ((freshRoots pool.layers.length 0 (identityLayer n)).cells[a][b])=identity n a b
 rw [fresh_roots_cell,identity_layer_cell]
 by_cases same : a=b <;> simp [same,identity,rootWeight]
end Ohlc.Witness
