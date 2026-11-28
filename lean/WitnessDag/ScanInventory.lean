import WitnessDag.Corruption
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.Witness
open Tropical Weighted

/-- Counts calls to f only. Not a bit-cost or total-operation counter. -/
structure ScanResult (α : Type) where
 value : Option (α×Int)
 evaluations : Nat

def measuredSelect {α : Type} (f : α→Weight) : List α→ScanResult α
 | []=>⟨none,0⟩
 | x::xs=>
  let head:=liftPick x (f x)
  let tail:=measuredSelect f xs
  ⟨choosePick head tail.value,tail.evaluations+1⟩

theorem measured_select_value {α : Type} (f : α→Weight) (xs : List α) :
 (measuredSelect f xs).value=select f xs := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [measuredSelect,select,ih]

theorem measured_select_evaluations {α : Type} (f : α→Weight) (xs : List α) :
 (measuredSelect f xs).evaluations=xs.length := by
 induction xs with
 | nil=>rfl
 | cons x xs ih=>simp only [measuredSelect,ih,List.length_cons]

def measuredEdgeChoice (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I) : ScanResult Code:=
 measuredSelect (Bridge.edgeValue I c pad neg r i j) (paddedCandidates I c)

theorem measured_edge_choice_exact (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) (i j : Bridge.Index I) :
 (measuredEdgeChoice I c pad neg r i j).value=edgeChoice I c pad neg r i j ∧
 (measuredEdgeChoice I c pad neg r i j).evaluations=(paddedCandidates I c).length :=
 ⟨measured_select_value _ _,measured_select_evaluations _ _⟩

theorem sum_constant {α : Type} (xs : List α) (f : α→Nat) (m : Nat) (same : ∀x∈xs,f x=m) :
 (xs.map f).sum=xs.length*m := by
 induction xs with
 | nil=>simp
 | cons x xs ih=>
  simp only [List.map_cons,List.sum_cons,List.length_cons,same x List.mem_cons_self]
  rw [ih (fun y hy=>same y (List.mem_cons_of_mem x hy)),Nat.succ_mul]
  omega

def leafTableEvaluations (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) : Nat:=
 ((List.finRange (Bridge.vertices I).length).map (fun i=>
  ((List.finRange (Bridge.vertices I).length).map (fun j=>(measuredEdgeChoice I c pad neg r i j).evaluations)).sum)).sum

theorem leaf_table_evaluations (I : Instance) (c : Component) (pad neg : Bool) (r : Nat) :
 leafTableEvaluations I c pad neg r=(Bridge.vertices I).length*(Bridge.vertices I).length*(paddedCandidates I c).length := by
 have row : ∀i : Bridge.Index I,((List.finRange (Bridge.vertices I).length).map
  (fun j=>(measuredEdgeChoice I c pad neg r i j).evaluations)).sum=(Bridge.vertices I).length*(paddedCandidates I c).length:=by
  intro i
  exact (sum_constant _ _ _ (fun j _=>(measured_edge_choice_exact I c pad neg r i j).2)).trans (by simp)
 have all:=sum_constant (List.finRange (Bridge.vertices I).length) _ _ (fun i _=>row i)
 simpa only [leafTableEvaluations,List.length_finRange,Nat.mul_assoc] using all

theorem two_leaf_tables_evaluations (I : Instance) (c : Component) (pad neg : Bool) :
 leafTableEvaluations I c pad neg 0+leafTableEvaluations I c pad neg 1=
 2*(Bridge.vertices I).length*(Bridge.vertices I).length*(paddedCandidates I c).length := by
 rw [leaf_table_evaluations,leaf_table_evaluations]
 rw [Nat.two_mul,Nat.add_mul,Nat.add_mul]
end Ohlc.Witness
