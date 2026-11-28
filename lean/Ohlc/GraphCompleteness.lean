import Ohlc.GraphPlanEmission

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def isMarked : Component → Prop
  | .markedLive | .markedNonloss | .markedLoss => True
  | _ => False

def markedOf : Terminal → Component
  | .live => .markedLive
  | .nonloss => .markedNonloss
  | .loss => .markedLoss

theorem marked_of_terminal (t : Terminal) : (markedOf t).terminal=t := by cases t <;> rfl
theorem marked_of_marked (t : Terminal) : isMarked (markedOf t) := by cases t <;> trivial

theorem disable_accepts (P : Params) (t : Terminal) (c : Nat)
    (notLive : t≠.live) (quota : endQuota P c (.disabled t)) :
    accepts P (markedOf t) c := by
  cases t <;> simp_all [endQuota,markedOf,accepts]

theorem disabled_control (t : Terminal) (c : Nat) (notLive : t≠.live) :
    terminalControl t c (.disabled c) := by
  cases t <;> simp_all [terminalControl]

theorem critical_head (P : Params) (S : List Int) (s : State) (qs : List (List Int))
    (critical : CriticalSchedule P S s qs) : criticalControl S s.control := by
  cases qs with
  | nil => exact critical
  | cons xs qs => exact critical.1

theorem critical_live_retained (I : Instance) (l : Live) (c : Nat) :
    criticalControl I.critical (l.control c) ↔ liveRetained I l := by cases l <;> rfl

theorem retained_finish_control (I : Instance) (f : Finish) (c : Nat)
    (critical : criticalControl I.critical (f.control c)) : finishRetained I f := by
  cases f with
  | live l => exact (critical_live_retained I l c).mp critical
  | disabled t => trivial

theorem scheduled_disabled_identity (P : Params)
    {p q : Int} {s t : State} {bs : List Candle} {qs : List (List Int)}
    (run : ScheduledRun P p s bs qs q t) (j : Nat) (R : Int)
    (state : s=⟨.disabled j,R⟩) :
    t=⟨.disabled j,R⟩ ∧ schedulePeaks P s qs=[] := by
  induction run with
  | nil => exact ⟨state,rfl⟩
  | @cons p s b bs qs q t ho path tail ih =>
    have eq : runTicks P s path.ticks=⟨.disabled j,R⟩ := by
      rw [state,disabled_run_absorbs]
    have ht := ih eq
    exact ⟨ht.1,by simpa only [schedulePeaks,state,disabled_exits_empty,
      disabled_run_absorbs,List.nil_append] using ht.2⟩

theorem walk_peaks_append (xs ys : List Code) :
    walkPeaks (xs++ys)=walkPeaks xs++walkPeaks ys := by
  simp only [walkPeaks,List.flatMap_append]

/-- Completeness for a concrete critical schedule; the original price lists are fixed. -/
theorem critical_complete_from (I : Instance) (bs : List Candle) :
    ∀ (p : Int) (s : State) (qs : List (List Int)) (q : Int) (t : State),
      ScheduledRun I.params p s bs qs q t →
      ∀ (pre : List Candle) (l : Live) (completed : Nat) (R : Int),
      I.bars=pre++bs → p=boundaryPrice I pre.length →
      s=⟨l.control completed,R⟩ → ValidAt I.params p s →
      CriticalSchedule I.params I.critical s qs →
      ∃ component es c w, isMarked component ∧
        PhysicalWalk I (.boundary pre.length l) es (.terminal component.terminal) c w ∧
        accepts I.params component (completed+c) ∧
        t.control.completed=completed+c ∧ terminalControl component.terminal (completed+c) t.control ∧
        marked I.params q t=R+w ∧ walkPeaks es=schedulePeaks I.params s qs := by
  induction bs with
  | nil =>
    intro p s qs q t run pre l completed R split price state valid critical
    subst s
    cases run
    have idx : N I=pre.length := by simp [N,split]
    have cq := (live_valid_iff I.params p l completed R).mp valid
    have keep := (critical_live_retained I l completed).mp critical
    have sourceOk : vertexValid I (.boundary (N I) l) :=
      ⟨Nat.le_refl _,keep,by rw [idx,← price]; exact cq.2⟩
    have edge : PhysicalEdge I (.marking l) := ⟨keep,sourceOk,trivial⟩
    refine ⟨.markedLive,[.marking l],0,mark I.params (boundaryPrice I (N I)) l,
      trivial,?_,?_,?_,?_,?_,rfl⟩
    · simpa only [source,target,resource,weight,idx] using one_edge I _ edge
    · change completed+0≤I.params.K-1; omega
    · simpa using live_completed l completed
    · exact ⟨l,rfl⟩
    · rw [mark_live_control,price,← idx]
  | cons b bs ih =>
    intro p s qs q t run pre l completed R split price state valid critical
    subst s
    cases run with
    | @cons p s b bs tailqs q t ho path tail =>
      have hbar := bar_prefix I pre b bs split
      have hi : pre.length<N I := by
        have len := congrArg List.length split
        simp only [List.length_append,List.length_cons] at len
        unfold N; omega
      have vb : ValidAt I.params b.O ⟨l.control completed,R⟩ := by rw [ho]; exact valid
      obtain ⟨headCritical,stopCritical,tailCritical⟩ := critical
      have finishCritical := critical_head I.params I.critical _ _ tailCritical
      obtain ⟨finish,plan,hout,quota⟩ :=
        candle_plan_from_path I.params b I.critical l completed R path vb stopCritical finishCritical
      let ms := exitPeaks I.params ⟨l.control completed,R⟩ path.ticks
      have retained : finishRetained I finish := by
        apply retained_finish_control I finish (completed+ms.length)
        rw [← hout]
        exact finishCritical
      have sourceOk : vertexValid I (.boundary pre.length l) :=
        ⟨by omega,(critical_live_retained I l completed).mp headCritical,
          by rw [← price]; exact ((live_valid_iff I.params p l completed R).mp valid).2⟩
      have opening : (bar I pre.length).O=boundaryPrice I pre.length := by rw [hbar,ho,price]
      have graphPlan : CandlePlan I.params (bar I pre.length) I.critical l ms finish := by
        rw [hbar]; exact plan
      obtain ⟨localCodes,localWalk,localPeaks⟩ :=
        candle_plan_emission I pre.length hi l graphPlan sourceOk opening retained
      have nextsplit : I.bars=(pre++[b])++bs := by
        simpa only [List.append_assoc,List.singleton_append] using split
      have nextprice := prefix_next_price I pre b bs split
      let cash := R+gains I.params ms
      have stateeq : runTicks I.params ⟨l.control completed,R⟩ path.ticks =
          ⟨finish.control (completed+ms.length),cash⟩ := by
        rw [state_of_control hout]
        congr 1
        exact run_cash_formula I.params _ _
      have vt := candle_valid I.params b vb ⟨path,rfl⟩
      cases finish with
      | live ll =>
        obtain ⟨component,rest,rc,rw,markedComp,remaining,accepted,count,kind,score,peaks⟩ :=
          ih b.C _ tailqs q t tail (pre++[b]) ll (completed+ms.length) cash
            nextsplit nextprice stateeq vt tailCritical
        have rem : PhysicalWalk I (.boundary (pre.length+1) ll) rest
            (.terminal component.terminal) rc rw := by
          simpa only [List.length_append,List.length_cons,List.length_nil] using remaining
        have both := walk_append I (PhysicalEdge I) localWalk rem
        refine ⟨component,localCodes++rest,ms.length+rc,gains I.params ms+rw,
          markedComp,both,?_,?_,?_,?_,?_⟩
        · simpa only [Nat.add_assoc] using accepted
        · simpa only [Nat.add_assoc] using count
        · simpa only [Nat.add_assoc] using kind
        · rw [score]
          change R+gains I.params ms+rw=R+(gains I.params ms+rw)
          exact Int.add_assoc _ _ _
        · rw [walk_peaks_append,localPeaks,peaks,schedulePeaks]
      | disabled terminal =>
        have notLive := candle_good_finish I.params b I.critical l plan
        have tailEnd := scheduled_disabled_identity I.params tail (completed+ms.length) cash stateeq
        have finalState := tailEnd.1
        refine ⟨markedOf terminal,localCodes,ms.length,gains I.params ms,
          marked_of_marked terminal,?_,?_,?_,?_,?_,?_⟩
        · simpa only [marked_of_terminal] using localWalk
        · exact disable_accepts I.params terminal _ notLive quota
        · rw [finalState]; rfl
        · rw [finalState,marked_of_terminal]
          exact disabled_control terminal _ notLive
        · rw [finalState]
          simp only [marked,Control.isActive,Bool.false_eq_true,if_false,Int.add_zero]
          rfl
        · rw [localPeaks,schedulePeaks,tailEnd.2,List.append_nil]

theorem critical_execution_complete (I : Instance) (e : DetailedExecution I)
    (critical : CriticalSchedule I.params I.critical initial e.ticks) :
    ∃ component es c w, isMarked component ∧ Accepted I component es c w ∧
      e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
      marked I.params e.finalPrice e.terminal=w ∧
      walkPeaks es=schedulePeaks I.params initial e.ticks := by
  obtain ⟨component,es,c,w,ismarked,walk,accepted,count,kind,score,peaks⟩ :=
    critical_complete_from I I.bars I.first.O initial e.ticks e.finalPrice e.terminal e.run
      [] .waiting 0 0 rfl rfl rfl (initial_valid I.params I.start_below_entry) critical
  exact ⟨component,es,c,w,ismarked,⟨walk,by simpa using accepted⟩,
    by simpa using count,by simpa using kind,by simpa using score,peaks⟩

end Weighted
end Ohlc
