import WitnessDag.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.Witness
open Tropical Weighted

def forgeRootGain {n : Nat} (roots : Roots n) (a b : Fin n) : Roots n:=
 ⟨roots.count,Vector.ofFn (fun i=>Vector.ofFn (fun j=>if i=a ∧ j=b then
  (roots.cells[i][j]).map (fun r=>{r with gain:=r.gain+1}) else roots.cells[i][j]))⟩

theorem forged_root_cell {n : Nat} (roots : Roots n) (a b : Fin n) :
 (forgeRootGain roots a b).cells[a][b]=(roots.cells[a][b]).map (fun r=>{r with gain:=r.gain+1}) := by
 simp [forgeRootGain]

/-- A local pool checker cannot validate a separately supplied cached root.
 This is a checker-boundary counterexample, not a controller or DAG-size defect. -/
theorem finite_root_forgery_invalid (I : Instance) (pool : Pool (Bridge.vertices I).length)
 (roots : Roots (Bridge.vertices I).length) (valid : roots.Valid I pool)
 (i j : Bridge.Index I) (r : Root (Bridge.vertices I).length) (present : roots.cells[i][j]=some r) :
 ¬(forgeRootGain roots i j).Valid I pool := by
 intro bad
 have altered : (forgeRootGain roots i j).cells[i][j]=some {r with gain:=r.gain+1}:=by
  rw [forged_root_cell,present];rfl
 obtain ⟨a,ha,_,_,_,ga⟩:=valid i j r present
 obtain ⟨b,hb,_,_,_,gb⟩:=bad i j {r with gain:=r.gain+1} altered
 change pool.lookup r.reference=some b at hb
 have same : a=b:=Option.some.inj (ha.symm.trans hb)
 subst b
 change a.gain=r.gain+1 at gb
 omega

def forgeState {n : Nat} (state : State n) (i j : Fin n) : State n:=⟨state.pool,forgeRootGain state.roots i j⟩

theorem checker_unchanged_by_root_forgery (I : Instance) (c : Component) (pad neg : Bool)
 (state : State (Bridge.vertices I).length) (i j : Bridge.Index I) :
 checkPool I c pad neg (forgeState state i j).pool=checkPool I c pad neg state.pool := rfl

theorem constructed_forgery_regression (I : Instance) (c : Component) (pad neg : Bool) (t : Nat)
 (i j : Bridge.Index I) (r : Root (Bridge.vertices I).length)
 (finite : (query I c pad neg t).roots.cells[i][j]=some r) :
 checkPool I c pad neg (forgeState (query I c pad neg t) i j).pool=true ∧
 ¬(forgeState (query I c pad neg t) i j).roots.Valid I (forgeState (query I c pad neg t) i j).pool :=
 ⟨query_checked I c pad neg t,finite_root_forgery_invalid I _ _ (query_correct I c pad neg t).2 i j r finite⟩
end Ohlc.Witness
