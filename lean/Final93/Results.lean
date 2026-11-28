import Final93.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace Ohlc.Final93
open Storage Bit Arena Tropical Weighted Total WitnessCertificate WitnessFinish Witness GuardedVerifier

def ResultsCorrect (I : Instance) (r : Scatter.Results) : Prop :=
  Represents r.markedLo (ControllerMarked I) ∧ RepresentsMaximum r.markedHi (ControllerMarked I) ∧
  Represents r.quotaLo (ControllerQuota I) ∧ RepresentsMaximum r.quotaHi (ControllerQuota I) ∧
  (r.quotaEmpty=true ↔ ¬∃ w,ControllerQuota I w) ∧
  (∃ lo,r.markedLo=.finite lo) ∧ (∃ hi,r.markedHi=.finite hi)

theorem results_from_core (I : Instance) (r : Scatter.Results) (gap : GaplessFrom I.first.O I.bars)
    (proof : Represents r.markedLo (ControllerMarked I) ∧ RepresentsMaximum r.markedHi (ControllerMarked I) ∧
      Represents r.quotaLo (ControllerQuota I) ∧ RepresentsMaximum r.quotaHi (ControllerQuota I) ∧
      (r.quotaEmpty=true ↔ ¬∃ w,ControllerQuota I w)) : ResultsCorrect I r := by
  obtain ⟨p,present⟩ := (marked_support_nonempty I gap).1
  obtain ⟨l,lo,_,_⟩ := Bridge.minimum_bound _ _ proof.1 p present
  obtain ⟨h,hi,_,_⟩ := Bridge.maximum_bound _ _ proof.2.1 p present
  exact ⟨proof.1,proof.2.1,proof.2.2.1,proof.2.2.2.1,proof.2.2.2.2,⟨l,lo⟩,⟨h,hi⟩⟩

def NumericalFacts (I : Instance) (b : Nat) (fit : InputFits I b) : Prop :=
  let out := TenStore.evaluate I b fit
  out.value=Preparation.evaluate I ∧
  (∀ i : Fin 10, TenStore.ScalarRep (TenStore.get out.queries.heaps i) (global_large I b)
    (TenStore.get out.queries.refs i) (TenStore.componentValue I (TenStore.componentAt i) (TenStore.signAt i))) ∧
  (∀ i : Fin 10,
    let c := TenStore.componentAt i
    let neg := TenStore.signAt i
    let raw := scoreAt I b fit i
    raw=Bridge.optimum I c true neg (budget I.params c) (Bridge.sourceIndex I) (Bridge.terminalIndex I c) ∧
    (if neg then negate raw else raw)=TenStore.componentValue I c neg ∧
    Represents raw (Bridge.Reach I c true neg (Bridge.decode I (Bridge.sourceIndex I))
      (Bridge.decode I (Bridge.terminalIndex I c)) (budget I.params c))) ∧
  (∀ id : Fin 11,(TenStore.arenaAt out id).next<2^(globalWidth I b) ∧
    (TenStore.arenaAt out id).allocatedWords<2^(globalWidth I b)) ∧
  TenStore.totalWords out*globalWidth I b≤480000000*(N I+1)^6*
    (ceilLog2 (I.params.K+1)+1)*combinedWidth I b ∧
  out.bitOperations≤2000000000000000000*budgetFactor I b ∧
  (evaluateWork I).value=out.value ∧
  (evaluateWork I).totalCharge≤2000000000*(N I+1)^6*ceilLog2 (I.params.K+1) ∧
  (GaplessFrom I.first.O I.bars → ResultsCorrect I out.value)

theorem numerical_facts (I : Instance) (b : Nat) (fit : InputFits I b) : NumericalFacts I b fit := by
  unfold NumericalFacts
  dsimp only
  obtain ⟨value,_,_,scalars,cap,_,_,storage,_,_,_,_,cost,_⟩ := TenStore.complete_ten_query_root I b fit
  refine ⟨value,scalars,?_,cap,storage,?_,(measured_evaluator_exact I).trans value.symm,
    end_to_end_arithmetic_bound I,fun gap=>results_from_core I _ gap (TenStore.controller_output_correct I b fit gap)⟩
  · intro i
    let c := TenStore.componentAt i
    let neg := TenStore.signAt i
    let t := budget I.params c
    have raw := (independent_score I b fit i).trans
        (congrArg (fun f=>f (Bridge.sourceIndex I) (Bridge.terminalIndex I c)) (query_optimum I c true neg t))
    refine ⟨raw,?_,?_⟩
    · rw [← Witness.component_reference]
      exact congrArg (fun x=>if neg then negate x else x) (independent_score I b fit i)
    · change scoreAt I b fit i=Bridge.optimum I c true neg t (Bridge.sourceIndex I) (Bridge.terminalIndex I c) at raw
      rw [raw]
      exact Bridge.optimum_represents I c true neg t _ _
  · unfold budgetFactor
    simpa only [Nat.mul_assoc] using cost

def ConstructionFacts (I : Instance) (b : Nat) (fit : InputFits I b) : Prop :=
  let out := construct I b fit
  WorldRep (TenStore.directorySpace I b) (runArenas I b fit) out ∧
  out.value=(TenStore.evaluate I b fit).value ∧
  (∀ i : Fin 10, OneOK I b fit (TenStore.componentAt i) true (TenStore.signAt i) (TenStore.get out.arenas i) ∧
    ArenaNodes I b fit i (TenStore.get out.arenas i) ∧ hitWeight (terminalAt out.arenas i)=scoreAt I b fit i) ∧
  (∀ g : Goal, g.value out.value=.infinity ↔ g.pick out.winners=none) ∧
  (∀ (g : Goal) (p : Choice (globalWidth I b)), g.pick out.winners=some p →
    ∃ root : Root (Bridge.vertices I).length,
      p.2.root (Bridge.vertices I).length=some root ∧
      decodeWire p.2.score=.finite root.gain ∧ p.2.count.val=budget I.params (TenStore.componentAt p.1) ∧
      p.2.address.val<(TenStore.get out.arenas p.1).heap.next ∧
      g.value out.value=.finite (Bridge.sign (TenStore.signAt p.1) root.gain)) ∧
  (∀ addr : TenStore.ArenaAddress (globalWidth I b),
    TenStore.decodeArenaAddress (globalWidth I b) (TenStore.encodeArenaAddress addr).1
      (TenStore.encodeArenaAddress addr).2.1 (TenStore.encodeArenaAddress addr).2.2=some addr ∧
    natWidth (TenStore.encodeArenaAddress addr).1+natWidth (TenStore.encodeArenaAddress addr).2.1+
      natWidth (TenStore.encodeArenaAddress addr).2.2≤164*combinedWidth I b) ∧
  (∀ i : Fin 10,(TenStore.get out.arenas i).heap.next<2^(globalWidth I b) ∧
    (TenStore.get out.arenas i).heap.allocatedWords<2^(globalWidth I b)) ∧
  out.output.next<2^(globalWidth I b) ∧
  TenStore.sum (TenStore.map (fun a => a.heap.allocatedWords) out.arenas)+out.output.allocatedWords≤
    7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) ∧
  TenStore.sum (TenStore.map (fun a => a.state.pool.nodeSlots) (WitnessIntegration.buildWitnesses I b fit).queries)≤
    80*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1) ∧
  out.bitOperations≤2031000000000000000*budgetFactor I b ∧
  (GaplessFrom I.first.O I.bars → ResultsCorrect I out.value)

theorem construction_facts (I : Instance) (b : Nat) (fit : InputFits I b) : ConstructionFacts I b fit := by
  unfold ConstructionFacts
  dsimp only
  obtain ⟨rep,value,all,nodes,raw,_,abs,addr,cap,endCap,words,dag,cost⟩ :=
    complete_construction_root I b fit
  exact ⟨rep,value,fun i=>⟨all i,nodes i,(raw i).trans (independent_score I b fit i).symm⟩,
    abs,winning_finite I b fit,addr,cap,endCap,words,dag,cost,fun gap=>results_from_core I _ gap (actual_controller_outputs I b fit gap)⟩

end Ohlc.Final93

