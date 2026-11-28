import WitnessIntegration.Source
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
namespace Ohlc.WitnessIntegration
open Tropical Weighted Efficient Witness Bit

structure Query (n : Nat) where
  state : Witness.State n
  terminal : Option (Root n)

def runCore {n : Nat} (d : Source n) (t : Nat) : Query n :=
  let s := core d t
  ⟨s,do let i ← d.start
        let j ← d.finish
        s.roots.cells[i][j]⟩

theorem run_core_cast {n m : Nat} (h : n=m) (d : Source n) (t : Nat) :
    cast (congrArg Query h) (runCore d t)=runCore (cast (congrArg Source h) d) t := by
  subst m
  rfl

def runQuery (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) (t : Nat) :
    Query (Bridge.vertices I).length :=
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  cast (congrArg Query r.canonical) (runCore d t)

theorem run_query_correct (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) (t : Nat) :
    let q := runQuery I b fit c pad neg t
    q.state.pool.Good I c pad neg ∧ q.state.roots.Valid I q.state.pool ∧
    q.state.roots.count=t ∧ q.state.roots.matrix=(Witness.query I c pad neg t).roots.matrix ∧
    q.terminal=q.state.roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I c] ∧
    q.state.pool.nodeSlots≤(2*binaryDepth t+6)*(Bridge.vertices I).length*(Bridge.vertices I).length := by
  let r := ProvenancePass.complete I b fit c pad neg
  dsimp only [runQuery]
  rw [run_core_cast r.canonical]
  let d := cast (congrArg Source r.canonical) (sourceOf I b fit c r (complete_room I b fit c pad neg))
  have ok : Correct I c pad neg d := complete_source_correct I b fit c pad neg
  have valid := core_correct I c pad neg d ok t
  refine ⟨valid.1,valid.2,core_count d t,core_matrix I c pad neg d ok t,?_,core_slots d t⟩
  change (do let i ← d.start; let j ← d.finish; (core d t).roots.cells[i][j])=_
  rw [ok.start,ok.finish]
  rfl

theorem run_query_raw (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    rootWeight (runQuery I b fit c true neg (budget I.params c)).terminal=componentRaw I c neg := by
  obtain ⟨_,_,_,matrix,terminal,_⟩ := run_query_correct I b fit c true neg (budget I.params c)
  rw [terminal,componentRaw,←matrix,Roots.matrix,entries_tabulate]

theorem run_query_quota_slots (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (t : Nat) (small : t≤I.params.K) :
    (runQuery I b fit c pad neg t).state.pool.nodeSlots≤
      8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+
      8*(Bridge.vertices I).length*(Bridge.vertices I).length := by
  have depth := binary_depth_mono small
  rw [←Total.ceil_log2_quota I.params] at depth
  have coeff : 2*binaryDepth t+6≤8*Total.ceilLog2 (I.params.K+1)+8 := by omega
  have scaled := Nat.mul_le_mul_right (Bridge.vertices I).length (Nat.mul_le_mul_right (Bridge.vertices I).length coeff)
  have bound := Nat.le_trans (run_query_correct I b fit c pad neg t).2.2.2.2.2 scaled
  have eq : (8*Total.ceilLog2 (I.params.K+1)+8)*(Bridge.vertices I).length*(Bridge.vertices I).length=
      8*(Bridge.vertices I).length*(Bridge.vertices I).length*Total.ceilLog2 (I.params.K+1)+8*(Bridge.vertices I).length*(Bridge.vertices I).length := by
    rw [Nat.add_mul,Nat.add_mul]
    ac_rfl
  rwa [eq] at bound
end Ohlc.WitnessIntegration

