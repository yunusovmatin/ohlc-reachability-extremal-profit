import Ohlc.GraphFactorisation

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def objective (P : Params) (component : Component) (p : Int) (s : State) : Int :=
  match component with
  | .markedLive | .markedNonloss | .markedLoss => marked P p s
  | .quotaNonloss | .quotaLoss => s.cash

def terminalControl (t : Terminal) (c : Nat) (control : Control) : Prop :=
  match t with
  | .live => ∃ l : Live, control=l.control c
  | .nonloss | .loss => control=.disabled c

theorem mark_live_control (P : Params) (p : Int) (l : Live) (c : Nat) (R : Int) :
    marked P p ⟨l.control c,R⟩=R+mark P p l := by
  cases l <;> rfl

theorem objective_disabled (P : Params) (component : Component) (p : Int) (c : Nat) (R : Int) :
    objective P component p ⟨.disabled c,R⟩=R := by
  cases component <;> simp [objective,marked,Control.isActive]

theorem get_prefix_head {α : Type} (pre : List α) (b : α) (bs : List α) :
    (pre++b::bs)[pre.length]?=some b := by
  induction pre with
  | nil => rfl
  | cons a pre ih => exact ih

theorem bar_prefix (I : Instance) (pre : List Candle) (b : Candle) (bs : List Candle)
    (split : I.bars=pre++b::bs) : bar I pre.length=b := by
  unfold bar
  rw [split,get_prefix_head]
  rfl

theorem prefix_next_price (I : Instance) (pre : List Candle) (b : Candle) (bs : List Candle)
    (split : I.bars=pre++b::bs) :
    b.C=boundaryPrice I (pre++[b]).length := by
  simp only [List.length_append,List.length_cons,List.length_nil,boundaryPrice]
  rw [bar_prefix I pre b bs split]

theorem scheduled_end (I : Instance) {p q : Int} {s t : State}
    {bs : List Candle} {qs : List (List Int)}
    (run : ScheduledRun I.params p s bs qs q t)
    (pre : List Candle) (split : I.bars=pre++bs)
    (price : p=boundaryPrice I pre.length) : q=boundaryPrice I (N I) := by
  induction run generalizing pre with
  | nil =>
    have eq : N I=pre.length := by simp [N,split]
    simpa [eq] using price
  | @cons p s b bs qs q t ho path tail ih =>
    apply ih (pre++[b])
    · simpa only [List.append_assoc,List.singleton_append] using split
    · exact prefix_next_price I pre b bs split

theorem disabled_suffix (P : Params) (bs : List Candle) (p : Int)
    (gap : GaplessFrom p bs) (j : Nat) (R : Int) :
    ∃ qs q, ScheduledRun P p ⟨.disabled j,R⟩ bs qs q ⟨.disabled j,R⟩ ∧
      schedulePeaks P ⟨.disabled j,R⟩ qs=[] := by
  induction bs generalizing p with
  | nil => exact ⟨[],p,.nil _ _,rfl⟩
  | cons b bs ih =>
    obtain ⟨qs,q,hr,hp⟩ := ih b.C gap.2
    let path := canonicalCandlePath b
    refine ⟨path.ticks::qs,q,.cons gap.1 path ?_,?_⟩
    · simpa only [disabled_run_absorbs] using hr
    · simp only [schedulePeaks,disabled_exits_empty,disabled_run_absorbs,List.nil_append,hp]

def goodFinish : Finish → Prop
  | .live _ => True
  | .disabled t => t≠.live

theorem exit_terminal_not_live (P : Params) (f : Int) : exitTerminal P f≠.live := by
  unfold exitTerminal
  split <;> decide

theorem post_good_finish (P : Params) (b : Candle) (S : List Int)
    {z : Bool} {ms : List Int} {out : Finish} (plan : PostPlan P b S z ms out) :
    goodFinish out := by
  induction plan with
  | waiting close => trivial
  | active z h critical high bounds supplied => trivial
  | loss z f fs out critical domain losing tail ih => exact ih
  | disable z f critical domain => exact exit_terminal_not_live P f

theorem candle_good_finish (P : Params) (b : Candle) (S : List Int)
    (l : Live) {ms : List Int} {out : Finish} (plan : CandlePlan P b S l ms out) :
    goodFinish out := by
  cases plan with
  | noStop guard => trivial
  | loss f fs out critical domain losing tail => exact post_good_finish P b S tail
  | disable f critical domain => exact exit_terminal_not_live P f

theorem accepted_disable_quota (P : Params) (component : Component)
    (t : Terminal) (c : Nat) (ht : component.terminal=t) (notLive : t≠.live)
    (accepted : accepts P component c) : endQuota P c (.disabled t) := by
  cases component <;> cases t <;> simp_all [Component.terminal,accepts,endQuota]

/-- Every accepted physical walk, including an early disabled tail, has a real schedule. -/
theorem physical_sound_from (I : Instance) (component : Component) (bs : List Candle) :
    ∀ (pre : List Candle) (p : Int) (l : Live) (completed : Nat) (R : Int)
      (es : List Code) (c : Nat) (w : Int),
      I.bars=pre++bs → p=boundaryPrice I pre.length →
      GaplessFrom p bs → l.valid I.params p →
      PhysicalWalk I (.boundary pre.length l) es (.terminal component.terminal) c w →
      accepts I.params component (completed+c) →
      ∃ qs t,
        ScheduledRun I.params p ⟨l.control completed,R⟩ bs qs
          (boundaryPrice I (N I)) t ∧
        schedulePeaks I.params ⟨l.control completed,R⟩ qs=walkPeaks es ∧
        t.control.completed=completed+c ∧
        terminalControl component.terminal (completed+c) t.control ∧
        objective I.params component (boundaryPrice I (N I)) t=R+w := by
  induction bs with
  | nil =>
    intro pre p l completed R es c w split price gap incoming walk accepted
    have hi : N I=pre.length := by simp [N,split]
    have factor := boundary_factorisation I walk pre.length l rfl component.terminal rfl
    rcases factor with ⟨hi',_⟩ | ⟨idx,last,word,hc,hw⟩
    · omega
    · have pe : p=boundaryPrice I (N I) := by simpa [hi] using price
      have live : component=.markedLive := by
        cases component <;> simp only [Component.terminal] at last
        all_goals try contradiction
        rfl
      subst component
      subst c
      subst es
      refine ⟨[],⟨l.control completed,R⟩,?_,rfl,?_,?_,?_⟩
      · simpa only [pe] using ScheduledRun.nil (P:=I.params) p ⟨l.control completed,R⟩
      · simpa using live_completed l completed
      · exact ⟨l,rfl⟩
      · simp only [objective,mark_live_control,hw]
  | cons b bs ih =>
    intro pre p l completed R es c w split price gap incoming walk accepted
    have hbar := bar_prefix I pre b bs split
    have hi : pre.length<N I := by
      have len := congrArg List.length split
      simp only [List.length_append,List.length_cons] at len
      unfold N
      omega
    have valid : ValidAt I.params p ⟨l.control completed,R⟩ :=
      (live_valid_iff I.params p l completed R).mpr
        ⟨accepted_walk_prefix_lt I component walk (by intro t h; contradiction) completed accepted,incoming⟩
    have inb : l.valid I.params b.O := by rw [gap.1]; exact incoming
    have vb : ValidAt I.params b.O ⟨l.control completed,R⟩ := by
      rw [gap.1]; exact valid
    have factor := boundary_factorisation I walk pre.length l rfl component.terminal rfl
    rcases factor with ⟨_,ms,out,rest,rc,rw,plan,remaining,hc,hw,hpeaks⟩ |
      ⟨idx,last,word,hcount,hweight⟩
    · rw [hbar] at plan
      have nextsplit : I.bars=(pre++[b])++bs := by
        simpa only [List.append_assoc,List.singleton_append] using split
      have nextprice := prefix_next_price I pre b bs split
      cases out with
      | live ll =>
        have acceptedTail : accepts I.params component ((completed+ms.length)+rc) := by
          have eq : completed+ms.length+rc=completed+c := by omega
          rw [eq]; exact accepted
        have quota : endQuota I.params (completed+ms.length) (.live ll) :=
          accepted_walk_prefix_lt I component remaining (by intro t h; contradiction) _ acceptedTail
        obtain ⟨path,eff⟩ := candle_plan_execution I.params b I.critical l plan completed inb quota
        let cash := R+gains I.params ms
        have stateeq : runTicks I.params ⟨l.control completed,R⟩ path.ticks =
            ⟨ll.control (completed+ms.length),cash⟩ := by
          have ctl := (eff R).1
          rw [state_of_control ctl]
          congr 1
          rw [run_cash_formula,(eff R).2]
        have vt := candle_valid I.params b vb ⟨path,rfl⟩
        rw [stateeq] at vt
        have nextvalid := (live_valid_iff I.params b.C ll (completed+ms.length) cash).mp vt
        have rem : PhysicalWalk I (.boundary (pre++[b]).length ll)
            rest (.terminal component.terminal) rc rw := by
          simpa only [List.length_append,List.length_cons,List.length_nil] using remaining
        obtain ⟨qs,t,run,peaks,count,kind,score⟩ :=
          ih (pre++[b]) b.C ll (completed+ms.length) cash rest rc rw
            nextsplit nextprice gap.2 nextvalid.2 rem acceptedTail
        refine ⟨path.ticks::qs,t,.cons gap.1 path ?_,?_,?_,?_,?_⟩
        · simpa only [stateeq] using run
        · rw [schedulePeaks,(eff R).2,stateeq,peaks]
          exact hpeaks.symm
        · simpa only [hc,Nat.add_assoc] using count
        · simpa only [hc,Nat.add_assoc] using kind
        · rw [score]
          change R+gains I.params ms+rw=R+w
          rw [hw,Int.add_assoc]
      | disabled tkind =>
        have terminalTail := physical_terminal_walk I remaining tkind rfl
        obtain ⟨rfl,ht,rfl,rfl⟩ := terminalTail
        have hekind : component.terminal=tkind := Vertex.terminal.inj ht
        have quota : endQuota I.params (completed+ms.length) (.disabled tkind) := by
          apply accepted_disable_quota I.params component tkind _ hekind
            (candle_good_finish I.params b I.critical l plan)
          simpa only [hc,Nat.add_zero] using accepted
        obtain ⟨path,eff⟩ := candle_plan_execution I.params b I.critical l plan completed inb quota
        let cash := R+gains I.params ms
        have stateeq : runTicks I.params ⟨l.control completed,R⟩ path.ticks =
            ⟨.disabled (completed+ms.length),cash⟩ := by
          have ctl := (eff R).1
          rw [state_of_control ctl]
          congr 1
          rw [run_cash_formula,(eff R).2]
        obtain ⟨qs,q,run,peaks⟩ := disabled_suffix I.params bs b.C gap.2 (completed+ms.length) cash
        have final := scheduled_end I run (pre++[b]) nextsplit nextprice
        rw [final] at run
        refine ⟨path.ticks::qs,⟨.disabled (completed+ms.length),cash⟩,
          .cons gap.1 path ?_,?_,?_,?_,?_⟩
        · simpa only [stateeq] using run
        · rw [schedulePeaks,(eff R).2,stateeq,peaks,List.append_nil]
          simpa only [walkPeaks,List.flatMap_nil,List.append_nil] using hpeaks.symm
        · simp only [Control.completed,hc,Nat.add_zero]
        · rw [hekind]
          cases tkind with
          | live => exact False.elim ((candle_good_finish I.params b I.critical l plan) rfl)
          | nonloss => simp only [terminalControl,hc,Nat.add_zero]
          | loss => simp only [terminalControl,hc,Nat.add_zero]
        · rw [objective_disabled]
          change R+gains I.params ms=R+w
          simp only [hw,Int.add_zero]
    · omega

theorem accepted_physical_soundness (I : Instance) (component : Component)
    (gapless : GaplessFrom I.first.O I.bars)
    (es : List Code) (c : Nat) (w : Int) (accepted : Accepted I component es c w) :
    ∃ e : DetailedExecution I,
      schedulePeaks I.params initial e.ticks=walkPeaks es ∧
      e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
      objective I.params component e.finalPrice e.terminal=w := by
  obtain ⟨qs,t,run,peaks,count,kind,score⟩ :=
    physical_sound_from I component I.bars [] I.first.O .waiting 0 0 es c w
      rfl rfl gapless I.start_below_entry accepted.1 (by simpa using accepted.2)
  exact ⟨⟨qs,_,t,run⟩,peaks,by simpa using count,by simpa using kind,by simpa using score⟩

end Weighted
end Ohlc
