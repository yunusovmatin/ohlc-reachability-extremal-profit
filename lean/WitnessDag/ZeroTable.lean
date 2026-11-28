import WitnessDag.Dag
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.Witness
open Tropical Weighted Efficient

structure ZeroKey (n : Nat) where
 isPath : Bool
 start : Fin n
 finish : Fin n
 deriving DecidableEq,Repr

def edgeKey {n : Nat} (i j : Fin n) : ZeroKey n:=⟨false,i,j⟩
def pathKey {n : Nat} (i j : Fin n) : ZeroKey n:=⟨true,i,j⟩

def zeroA (I : Instance) (c : Component) (pad neg : Bool) : Dense (Bridge.vertices I).length:=
 tabulate (Bridge.adjacency I c pad neg 0)
def zeroRank (I : Instance) (i : Bridge.Index I) : Nat:=rank I (Bridge.decode I i)
def zeroZ (I : Instance) (c : Component) (pad neg : Bool) : Dense (Bridge.vertices I).length:=
 closure (zeroA I c pad neg) (zeroRank I)

theorem actual_zero_ranked (I : Instance) (c : Component) (pad neg : Bool) : Ranked (entries (zeroA I c pad neg)) (zeroRank I) := by
 rw [zeroA,entries_tabulate]
 exact Bridge.zero_ranked I c pad neg

def keyPriority {n : Nat} (rank : Fin n→Nat) (key : ZeroKey n) : Nat:=if key.isPath then rank key.finish+1 else 0

def atomData (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) :
 Option (Node (Bridge.vertices I).length (ZeroKey (Bridge.vertices I).length)):=
 match edgeChoice I c pad neg 0 i j with
 | none=>none
 | some (e,w)=>some ⟨i,j,0,w,.edge e⟩

def pathData {n : Nat} (A Z : Dense n) (i j : Fin n) : Option (Node n (ZeroKey n)):=
 match zeroChoice A Z i j with
 | none=>none
 | some (none,w)=>some ⟨i,j,0,w,.empty⟩
 | some (some q,w)=>some ⟨i,j,0,w,.join (pathKey i q) (edgeKey q j)⟩

structure ZeroTable (n : Nat) where
 edges : Vector (Vector (Option (Node n (ZeroKey n))) n) n
 paths : Vector (Vector (Option (Node n (ZeroKey n))) n) n

def ZeroTable.lookup {n : Nat} (table : ZeroTable n) (key : ZeroKey n) : Option (Node n (ZeroKey n)):=
 if key.isPath then table.paths[key.start][key.finish] else table.edges[key.start][key.finish]

def buildZero (I : Instance) (c : Component) (pad neg : Bool) : ZeroTable (Bridge.vertices I).length:=
 let A:=zeroA I c pad neg
 let Z:=closure A (zeroRank I)
 ⟨Vector.ofFn (fun i=>Vector.ofFn (fun j=>atomData I c pad neg i j)),
  Vector.ofFn (fun i=>Vector.ofFn (fun j=>pathData A Z i j))⟩

theorem lookup_edge (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) :
 (buildZero I c pad neg).lookup (edgeKey i j)=atomData I c pad neg i j := by
 simp [buildZero,ZeroTable.lookup,edgeKey]

theorem lookup_path (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) :
 (buildZero I c pad neg).lookup (pathKey i j)=pathData (zeroA I c pad neg) (zeroZ I c pad neg) i j := by
 simp [buildZero,ZeroTable.lookup,pathKey,zeroZ]

def AtWeight {n : Nat} (table : ZeroTable n) (key : ZeroKey n) (w : Int) : Prop:=
 ∃node,table.lookup key=some node ∧ node.start=key.start ∧ node.finish=key.finish ∧ node.count=0 ∧ node.gain=w

theorem edge_at_weight (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) (w : Int)
 (finite : entries (zeroA I c pad neg) i j=.finite w) : AtWeight (buildZero I c pad neg) (edgeKey i j) w := by
 rw [zeroA,entries_tabulate] at finite
 obtain ⟨e,picked⟩:=(edge_choice_finite I c pad neg 0 i j w).mp finite
 refine ⟨⟨i,j,0,w,.edge e⟩,?_,rfl,rfl,rfl,rfl⟩
 rw [lookup_edge,atomData,picked]

theorem path_at_weight (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) (w : Int)
 (finite : entries (zeroZ I c pad neg) i j=.finite w) : AtWeight (buildZero I c pad neg) (pathKey i j) w := by
 obtain ⟨label,picked⟩:=(zero_choice_finite (zeroA I c pad neg) (zeroRank I) (actual_zero_ranked I c pad neg) i j w).mp finite
 change zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j=some (label,w) at picked
 cases label with
 | none=>
  refine ⟨⟨i,j,0,w,.empty⟩,?_,rfl,rfl,rfl,rfl⟩
  rw [lookup_path,pathData,picked]
 | some q=>
  refine ⟨⟨i,j,0,w,.join (pathKey i q) (edgeKey q j)⟩,?_,rfl,rfl,rfl,rfl⟩
  rw [lookup_path,pathData,picked]

theorem path_none (I : Instance) (c : Component) (pad neg : Bool) (i j : Bridge.Index I) :
 (buildZero I c pad neg).lookup (pathKey i j)=none ↔ entries (zeroZ I c pad neg) i j=.infinity := by
 rw [lookup_path]
 have absent:=zero_choice_absent (zeroA I c pad neg) (zeroRank I) (actual_zero_ranked I c pad neg) i j
 change zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j=none ↔ entries (zeroZ I c pad neg) i j=.infinity at absent
 have eq : pathData (zeroA I c pad neg) (zeroZ I c pad neg) i j=none ↔
  zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j=none := by
  cases picked : zeroChoice (zeroA I c pad neg) (zeroZ I c pad neg) i j with
  | none=>simp [pathData,picked]
  | some p=>cases p with | mk label w=>cases label <;> simp [pathData,picked]
 exact eq.trans absent
end Ohlc.Witness
