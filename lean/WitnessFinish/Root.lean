import WitnessFinish.World
import WitnessFinish.Nodes
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total Witness WitnessSchedule WitnessIntegration Arena
open TenStore (Ten get map sum componentAt signAt)
attribute [local irreducible] construct runArenas plan

theorem construct_rep (I : Instance) (b : Nat) (fit : InputFits I b) :
    WorldRep (TenStore.directorySpace I b) (runArenas I b fit) (construct I b fit) := by
  rw [construct.eq_def]
  exact world_rep (TenStore.directorySpace I b) (runArenas I b fit) (values_fit I b fit) (layoutWork I b)

theorem construct_query_at (I : Instance) (b : Nat) (fit : InputFits I b) (k : Fin 10) :
    get (construct I b fit).arenas k=runOne I b fit (componentAt k) true (signAt k) := by
  rw [(construct_rep I b fit).arenas,run_arenas_at]

theorem construct_value (I : Instance) (b : Nat) (fit : InputFits I b) :
    (construct I b fit).value=(TenStore.evaluate I b fit).value :=
  (construct_rep I b fit).value.trans ((plan_values I b fit).trans (WitnessIntegration.constructed_values I b fit))

theorem construct_component_score (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    hitWeight (terminalAt (construct I b fit).arenas i)=componentRaw I (componentAt i) (signAt i) := by
  rw [(construct_rep I b fit).arenas,hit_weight_canonical,WitnessIntegration.cached_scalar_value]

theorem construct_choice (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) :
    interpretedChoice (n:=(Bridge.vertices I).length) (g.pick (construct I b fit).winners)=
      WitnessIntegration.selectGroup (WitnessIntegration.tenQueries I b fit) g.ids := by
  rw [(construct_rep I b fit).winners,pick_plan]
  exact (choice_exact I b fit g.ids).1

theorem winning_origin (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) (p : Choice (globalWidth I b))
    (found : g.pick (construct I b fit).winners=some p) :
    p.1∈g.ids ∧ terminalAt (construct I b fit).arenas p.1=some p.2 := by
  have h := construct_rep I b fit
  rw [h.winners,pick_plan] at found
  rw [h.arenas]
  exact select_hits_origin (terminalAt (runArenas I b fit)) g.ids p found

theorem winning_finite (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) (p : Choice (globalWidth I b))
    (found : g.pick (construct I b fit).winners=some p) :
    ∃ root : Root (Bridge.vertices I).length,
      p.2.root (Bridge.vertices I).length=some root ∧
      decodeWire p.2.score=.finite root.gain ∧
      p.2.count.val=budget I.params (componentAt p.1) ∧
      p.2.address.val<(get (construct I b fit).arenas p.1).heap.next ∧
      g.value (construct I b fit).value=.finite (Bridge.sign (signAt p.1) root.gain) := by
  have source := (winning_origin I b fit g p found).2
  have query := construct_query_at I b fit p.1
  rw [terminalAt,query] at source
  obtain ⟨r,e,s,c,l⟩ := terminal_is_encoded I b fit _ true _ p.2 source
  refine ⟨r,e,s,c,by rw [query]; exact l,?_⟩
  have world := construct_rep I b fit
  have eq : g.value (planValues (plan (runArenas I b fit)).value)=choiceValue (g.pick (plan (runArenas I b fit)).value) := by
    cases g <;> rfl
  rw [world.value,eq,←world.winners,found]
  change (if signAt p.1 then negate (decodeWire p.2.score) else decodeWire p.2.score)=_
  rw [s]
  cases signAt p.1 <;> rfl

theorem historical_capacity (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := construct I b fit
    (∀ i : Fin 10,(get out.arenas i).heap.next<2^(globalWidth I b) ∧
      (get out.arenas i).heap.allocatedWords<2^(globalWidth I b)) ∧
    out.output.next<2^(globalWidth I b) ∧
    sum (map (fun a => a.heap.allocatedWords) out.arenas)+out.output.allocatedWords≤
      7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) := by
  let out := construct I b fit
  have world := construct_rep I b fit
  refine ⟨?_,?_,?_⟩
  · intro i
    change (get out.arenas i).heap.next<_ ∧ (get out.arenas i).heap.allocatedWords<_
    refine ⟨?_,?_⟩
    · rw [construct_query_at]
      exact (actual_one_root I b fit _ true _).capacity
    · rw [world.arenas]
      have size := arena_words_bound I b fit i
      have cap := words_capacity I b
      simp only [Nat.mul_assoc] at size cap
      omega
  · rw [world.next]
    have h := TenStore.directorySpace I b
    omega
  · rw [world.arenas,world.words]
    exact combined_words_bound I b fit

theorem unreachable_iff_absent (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal) :
    g.value (construct I b fit).value=.infinity ↔ g.pick (construct I b fit).winners=none := by
  constructor
  · intro impossible
    cases h : g.pick (construct I b fit).winners with
    | none => rfl
    | some p =>
      obtain ⟨r,_,_,_,_,w⟩ := winning_finite I b fit g p h
      rw [w] at impossible
      cases impossible
  · intro absent
    have w := construct_rep I b fit
    have same : g.value (planValues (plan (runArenas I b fit)).value)=choiceValue (g.pick (plan (runArenas I b fit)).value) := by
      cases g <;> rfl
    rw [w.value,same,←w.winners,absent]
    rfl

def ArenaNodes (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (a : Action (globalWidth I b) (QueryPacket (globalWidth I b))) : Prop :=
  let c := componentAt i
  let r := ProvenancePass.complete I b fit c true (signAt i)
  let d := sourceOf I b fit c r (complete_room I b fit c true (signAt i))
  ∀ key node,(core d (budget I.params c)).pool.lookup key=some node →
    StoredNode a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension a.value.handles key node

theorem construction_nodes (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    ArenaNodes I b fit i (get (construct I b fit).arenas i) := by
  rw [construct_query_at]
  exact original_nodes I b fit _ true _

/-- Whole constructor. The output arena stores only references and scores.
    The counted witness nodes belong to the exact ten represented pools. -/
theorem complete_construction_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := construct I b fit
    WorldRep (TenStore.directorySpace I b) (runArenas I b fit) out ∧
    out.value=(TenStore.evaluate I b fit).value ∧
    (∀ i : Fin 10, OneOK I b fit (componentAt i) true (signAt i) (get out.arenas i)) ∧
    (∀ i : Fin 10, ArenaNodes I b fit i (get out.arenas i)) ∧
    (∀ i : Fin 10, hitWeight (terminalAt out.arenas i)=componentRaw I (componentAt i) (signAt i)) ∧
    (∀ g : Goal, interpretedChoice (n:=(Bridge.vertices I).length) (g.pick out.winners)=
      WitnessIntegration.selectGroup (WitnessIntegration.tenQueries I b fit) g.ids) ∧
    (∀ g : Goal, g.value out.value=.infinity ↔ g.pick out.winners=none) ∧
    (∀ addr : TenStore.ArenaAddress (globalWidth I b),
      TenStore.decodeArenaAddress (globalWidth I b) (TenStore.encodeArenaAddress addr).1
        (TenStore.encodeArenaAddress addr).2.1 (TenStore.encodeArenaAddress addr).2.2=some addr ∧
      natWidth (TenStore.encodeArenaAddress addr).1+natWidth (TenStore.encodeArenaAddress addr).2.1+
        natWidth (TenStore.encodeArenaAddress addr).2.2≤164*combinedWidth I b) ∧
    (∀ i : Fin 10,(get out.arenas i).heap.next<2^(globalWidth I b) ∧
      (get out.arenas i).heap.allocatedWords<2^(globalWidth I b)) ∧
    out.output.next<2^(globalWidth I b) ∧
    sum (map (fun a => a.heap.allocatedWords) out.arenas)+out.output.allocatedWords≤
      7000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1) ∧
    sum (map (fun a => a.state.pool.nodeSlots) (WitnessIntegration.buildWitnesses I b fit).queries)≤
      80*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1) ∧
    out.bitOperations≤2031000000000000000*budgetFactor I b := by
  have hist := historical_capacity I b fit
  refine ⟨construct_rep I b fit,construct_value I b fit,?_,construction_nodes I b fit,
    construct_component_score I b fit,construct_choice I b fit,unreachable_iff_absent I b fit,
    (fun addr => ⟨TenStore.arena_address_roundtrip addr,TenStore.arena_address_width I b addr⟩),hist.1,hist.2.1,hist.2.2,WitnessIntegration.ten_target_node_bound I b fit,construct_cost I b fit⟩
  intro i
  rw [construct_query_at]
  exact actual_one_root I b fit _ true _

/-- The physically attaining execution is obtained from the root read out of
    the stored constructor. Only this theorem requires gapless input. -/
theorem constructed_physical (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal)
    (winner : Winner (Bridge.vertices I).length)
    (found : interpretedChoice (g.pick (construct I b fit).winners)=some winner)
    (gap : GaplessFrom I.first.O I.bars) :
    let c := componentAt winner.index
    let state := (WitnessIntegration.runQuery I b fit c true (signAt winner.index) (budget I.params c)).state
    ∃ node es completed, ∃ execution : DetailedExecution I,
      state.pool.lookup winner.reference=some node ∧
      expand state.pool.lookup (refPriority I winner.reference) winner.reference=some es ∧
      Accepted I c (stripPadding es) completed winner.profit ∧ budget I.params c=completed+paddingCount es ∧
      execution.terminal.control.completed=completed ∧ terminalControl c.terminal completed execution.terminal.control ∧
      schedulePeaks I.params Ohlc.initial execution.ticks=walkPeaks es ∧
      objective I.params c execution.finalPrice execution.terminal=winner.profit := by
  rw [construct_choice] at found
  exact WitnessIntegration.selected_winner_physical I b fit g.ids winner found gap

theorem actual_winner_attains (I : Instance) (b : Nat) (fit : InputFits I b) (g : Goal)
    (p : Choice (globalWidth I b)) (found : g.pick (construct I b fit).winners=some p)
    (gap : GaplessFrom I.first.O I.bars) :
    ∃ (r : Root (Bridge.vertices I).length) (winner : Winner (Bridge.vertices I).length),
      p.2.root (Bridge.vertices I).length=some r ∧ winner.index=p.1 ∧ winner.reference=r.reference ∧
      interpretedChoice (g.pick (construct I b fit).winners)=some winner ∧
      Attains I (WitnessIntegration.buildWitnesses I b fit) winner := by
  obtain ⟨r,ref,_,_,_,_⟩ := winning_finite I b fit g p found
  rcases p with ⟨i,hit⟩
  let winner : Winner (Bridge.vertices I).length :=
    ⟨i,r.reference,r.gain,Bridge.sign (signAt i) r.gain⟩
  have matchRoot : interpretedChoice (g.pick (construct I b fit).winners)=some winner := by
    rw [found]
    change hit.root (Bridge.vertices I).length=some r at ref
    simp [interpretedChoice,ref,winner]
  have chosen := matchRoot
  rw [construct_choice] at chosen
  exact ⟨r,winner,ref,rfl,rfl,matchRoot,WitnessIntegration.group_attains I b fit gap g.ids winner chosen⟩

theorem actual_controller_outputs (I : Instance) (b : Nat) (fit : InputFits I b)
    (gap : GaplessFrom I.first.O I.bars) :
    Represents (construct I b fit).value.markedLo (ControllerMarked I) ∧
    RepresentsMaximum (construct I b fit).value.markedHi (ControllerMarked I) ∧
    Represents (construct I b fit).value.quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (construct I b fit).value.quotaHi (ControllerQuota I) ∧
    ((construct I b fit).value.quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) := by
  rw [construct_value]
  exact TenStore.controller_output_correct I b fit gap

end Ohlc.WitnessFinish
