import WitnessDag.Pool
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.Witness
open Tropical Weighted Efficient
attribute [local irreducible] buildZero

structure Root (n : Nat) where
 reference : Ref n
 gain : Int
 deriving DecidableEq
structure Roots (n : Nat) where
 count : Nat
 cells : Vector (Vector (Option (Root n)) n) n

def rootWeight {n : Nat} : Option (Root n)→Weight
 | none=>.infinity
 | some r=>.finite r.gain

def Roots.matrix {n : Nat} (roots : Roots n) : Dense n:=tabulate (fun i j=>rootWeight roots.cells[i][j])

def Roots.Valid (I : Instance) (pool : Pool (Bridge.vertices I).length) (roots : Roots (Bridge.vertices I).length) : Prop:=
 ∀i j r,roots.cells[i][j]=some r → ∃node,pool.lookup r.reference=some node ∧
  node.start=i ∧ node.finish=j ∧ node.count=roots.count ∧ node.gain=r.gain

theorem roots_frame (I : Instance) (pool : Pool (Bridge.vertices I).length) (layer : Layer (Bridge.vertices I).length)
 (roots : Roots (Bridge.vertices I).length) (valid : roots.Valid I pool) : roots.Valid I (pool.extend layer) := by
 intro i j r found
 obtain ⟨node,look,start,finish,count,gain⟩:=valid i j r found
 exact ⟨node,pool_frame pool layer _ _ look,start,finish,count,gain⟩

def freshRoots {n : Nat} (s count : Nat) (layer : Layer n) : Roots n:=
 ⟨count,Vector.ofFn (fun i=>Vector.ofFn (fun j=>(layer[i][j]).map (fun node=>⟨.inr (s,i,j),node.gain⟩)))⟩

theorem fresh_roots_cell {n : Nat} (s count : Nat) (layer : Layer n) (i j : Fin n) :
 (freshRoots s count layer).cells[i][j]=(layer[i][j]).map (fun node=>⟨.inr (s,i,j),node.gain⟩) := by
 simp [freshRoots]

theorem fresh_roots_valid (I : Instance) (pool : Pool (Bridge.vertices I).length) (layer : Layer (Bridge.vertices I).length)
 (count : Nat) (info : ∀(i j : Bridge.Index I) (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)),layer[i][j]=some node → node.start=i ∧ node.finish=j ∧ node.count=count) :
 (freshRoots pool.layers.length count layer).Valid I (pool.extend layer) := by
 intro i j r found
 rw [fresh_roots_cell] at found
 rw [Option.map_eq_some_iff] at found
 obtain ⟨node,present,eq⟩:=found
 subst r
 have h:=info i j node present
 exact ⟨node,by rw [lookup_new_stage];exact present,h.1,h.2.1,h.2.2,rfl⟩

def zeroRoots {n : Nat} (table : ZeroTable n) : Roots n:=
 ⟨0,Vector.ofFn (fun i=>Vector.ofFn (fun j=>(table.paths[i][j]).map (fun node=>⟨.inl (pathKey i j),node.gain⟩)))⟩

theorem zero_roots_cell {n : Nat} (table : ZeroTable n) (i j : Fin n) :
 (zeroRoots table).cells[i][j]=(table.paths[i][j]).map (fun node=>⟨.inl (pathKey i j),node.gain⟩) := by
 simp [zeroRoots]

theorem path_meta (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I)
 (node : Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length))
 (found : pathData (zeroA I c pad neg) (zeroZ I c pad neg) i j=some node) :
 node.start=i ∧ node.finish=j ∧ node.count=0 ∧ entries (zeroZ I c pad neg) i j=.finite node.gain := by
 have value:=zero_choice_value (zeroA I c pad neg) (zeroRank I) (actual_zero_ranked I c pad neg) i j
 change pickWeight (zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j)=entries (zeroZ I c pad neg) i j at value
 cases picked : zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j with
 | none=>simp [pathData,picked] at found
 | some p=>
  rcases p with ⟨label,w⟩
  cases label <;> simp only [pathData,picked,Option.some.injEq] at found <;> subst node <;>
   exact ⟨rfl,rfl,rfl,by simpa only [picked,pickWeight] using value.symm⟩

theorem zero_roots_valid (I : Instance) (c : Component) (pad neg : Bool) :
 (zeroRoots (buildZero I c pad neg)).Valid I (initialPool I c pad neg) := by
 intro i j r found
 rw [zero_roots_cell,Option.map_eq_some_iff] at found
 obtain ⟨node,look,eq⟩:=found
 subst r
 have aspath : pathData (zeroA I c pad neg) (zeroZ I c pad neg) i j=some node:=by
  have l:=lookup_path I c pad neg i j
  change (buildZero I c pad neg).paths[i][j]=_ at l
  rw [←l];exact look
 have info:=path_meta I c pad neg i j node aspath
 refine ⟨node.mapRefs Sum.inl,?_,info.1,info.2.1,info.2.2.1,rfl⟩
 change ((buildZero I c pad neg).lookup (pathKey i j)).map (Node.mapRefs Sum.inl)=some _
 change ((buildZero I c pad neg).paths[i][j]).map (Node.mapRefs Sum.inl)=some _
 exact congrArg (Option.map (Node.mapRefs Sum.inl)) look

theorem zero_roots_matrix (I : Instance) (c : Component) (pad neg : Bool) :
 (zeroRoots (buildZero I c pad neg)).matrix=zeroZ I c pad neg := by
 apply Vector.ext
 intro i hi
 apply Vector.ext
 intro j hj
 let a : Bridge.Index I:=⟨i,hi⟩
 let b : Bridge.Index I:=⟨j,hj⟩
 have eq:=lookup_path I c pad neg a b
 change (buildZero I c pad neg).paths[a][b]=pathData (zeroA I c pad neg) (zeroZ I c pad neg) a b at eq
 change entries (zeroRoots (buildZero I c pad neg)).matrix a b=entries (zeroZ I c pad neg) a b
 rw [Roots.matrix,entries_tabulate]
 rw [zero_roots_cell,eq]
 cases found : pathData (zeroA I c pad neg) (zeroZ I c pad neg) a b with
 | none=>
  have absent:=(path_none I c pad neg a b).mp (by rw [lookup_path,found])
  simpa [rootWeight,found] using absent.symm
 | some node=>simpa [rootWeight,found] using (path_meta I c pad neg a b node found).2.2.2.symm
end Ohlc.Witness
