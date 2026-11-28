import Ohlc.GraphCompleteness

set_option autoImplicit false

namespace Ohlc
namespace Weighted

theorem rounded_control_critical (P : Params) (prices : List Int) (G : Int)
    (r : Int → Int) (maps : RoundSpec (critical prices P.E P.d G) P.E G r)
    (p : Int) (s s' : State) (valid : ValidAt P p s) (bound : PeakBound G s)
    (control : s'.control=roundControl r s.control) :
    criticalControl (critical prices P.E P.d G) s'.control := by
  rw [control]
  obtain ⟨ctl,R⟩ := s
  cases ctl with
  | waiting j => trivial
  | disabled j => trivial
  | active j h =>
    exact maps.member h valid.2.2.1 bound

theorem aligned_critical_schedule (P : Params) (prices : List Int) (G : Int)
    (r : Int → Int) (maps : RoundSpec (critical prices P.E P.d G) P.E G r)
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t')
    (valid : ValidAt P p s) (bound : PeakBound G s)
    (highs : ∀ b∈bars, b.H≤G) :
    CriticalSchedule P (critical prices P.E P.d G) s' qs' := by
  induction a with
  | nil p s s' history boundary =>
    exact rounded_control_critical P prices G r maps p s s' valid bound boundary.control
  | @cons p s s' history b bs qs qs' q t t' ho path path' boundary stops events classes tail ih =>
    have vo : ValidAt P b.O s := by simpa only [ho] using valid
    have ub : ∀ y∈path.ticks, y≤G := by
      intro y hy
      have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
      have hh := highs b List.mem_cons_self
      omega
    have ranges := exit_peak_bounds P vo bound path.units ub
    refine ⟨rounded_control_critical P prices G r maps p s s' valid bound boundary.control,?_,?_⟩
    · intro f hf
      rw [stops] at hf
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
      exact maps.member g (ranges g hg).1 (ranges g hg).2
    · exact ih (candle_valid P b vo ⟨path,rfl⟩) (run_peak_bound P bound ub)
        (fun z hz => highs z (List.mem_cons_of_mem b hz))

theorem below_entry_critical (P : Params) (S : List Int)
    {p q : Int} {s t : State} {bars : List Candle} {qs : List (List Int)}
    (run : ScheduledRun P p s bars qs q t) (state : s=initial)
    (highs : ∀ b∈bars, b.H<P.E) : CriticalSchedule P S s qs := by
  induction run with
  | nil => rw [state]; trivial
  | @cons p s b bs qs q t ho path tail ih =>
    have no := run_waiting_avoids_entry P 0 0 path.ticks (by
      intro y hy
      have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
      have hh := highs b List.mem_cons_self
      omega)
    have eq : runTicks P s path.ticks=initial := by rw [state]; exact no.1
    refine ⟨by rw [state]; trivial,?_,?_⟩
    · rw [state]
      intro f hf
      change f∈exitPeaks P ⟨.waiting 0,0⟩ path.ticks at hf
      rw [no.2] at hf
      simp at hf
    · exact ih eq (fun b hb => highs b (List.mem_cons_of_mem _ hb))

theorem normalised_is_critical (I : Instance) (e e' : DetailedExecution I)
    (r : Int → Int) (normal : Normalises I r e e')
    (maps : I.params.E≤I.globalHigh → RoundSpec I.critical I.params.E I.globalHigh r) :
    CriticalSchedule I.params I.critical initial e'.ticks := by
  by_cases he : I.params.E≤I.globalHigh
  · exact aligned_critical_schedule I.params (observedPrices I.bars) I.globalHigh r (maps he)
      normal.2 (initial_valid I.params I.start_below_entry) (by trivial) (global_high_bounds I)
  · apply below_entry_critical I.params I.critical e'.run rfl
    intro b hb
    have bound := global_high_bounds I b hb
    omega

theorem scheduled_gapless (P : Params) {p q : Int} {s t : State}
    {bars : List Candle} {qs : List (List Int)} (run : ScheduledRun P p s bars qs q t) :
    GaplessFrom p bars := by
  induction run with
  | nil => trivial
  | cons ho path tail ih => exact ⟨ho,ih⟩

theorem marked_objective (P : Params) (component : Component) (p : Int) (s : State)
    (markedQuery : isMarked component) : objective P component p s=marked P p s := by
  cases component <;> simp_all [isMarked,objective]

def ControllerMarked (I : Instance) (v : Int) : Prop :=
  ∃ e : DetailedExecution I, marked I.params e.finalPrice e.terminal=v

def GraphMarked (I : Instance) (v : Int) : Prop :=
  ∃ component es c, isMarked component ∧ Accepted I component es c v

def ControllerQuota (I : Instance) (v : Int) : Prop :=
  ∃ e : DetailedExecution I, e.terminal.control=.disabled I.params.K ∧ e.terminal.cash=v

def isQuota : Component → Prop
  | .quotaNonloss | .quotaLoss => True
  | _ => False

def GraphQuota (I : Instance) (v : Int) : Prop :=
  ∃ component es, isQuota component ∧ Accepted I component es I.params.K v

theorem graph_marked_sound (I : Instance) (gap : GaplessFrom I.first.O I.bars)
    (v : Int) (graph : GraphMarked I v) : ControllerMarked I v := by
  obtain ⟨component,es,c,query,accepted⟩ := graph
  obtain ⟨e,peaks,count,kind,score⟩ := accepted_physical_soundness I component gap es c v accepted
  exact ⟨e,by rw [← marked_objective I.params component e.finalPrice e.terminal query]; exact score⟩

/-- The existing checked Lemma 9.1 supplies the two critical executions. -/
theorem marked_brackets (I : Instance) (v : Int) (controller : ControllerMarked I v) :
    (∃ lo, GraphMarked I lo ∧ lo≤v) ∧ (∃ hi, GraphMarked I hi ∧ v≤hi) := by
  obtain ⟨e,score⟩ := controller
  obtain ⟨down,up,nd,nu,cashlo,cashhi,marklo,markhi,qlo,qhi⟩ := lemma_9_1 I e
  have cd := normalised_is_critical I e down I.floorPeak nd (instance_floor_spec I)
  have cu := normalised_is_critical I e up I.ceilPeak nu (instance_ceil_spec I)
  obtain ⟨dc,des,dcount,dw,dquery,da,_,_,ds,_⟩ := critical_execution_complete I down cd
  obtain ⟨uc,ues,ucount,uw,uquery,ua,_,_,us,_⟩ := critical_execution_complete I up cu
  exact ⟨⟨dw,⟨dc,des,dcount,dquery,da⟩,by omega⟩,
    ⟨uw,⟨uc,ues,ucount,uquery,ua⟩,by omega⟩⟩

theorem critical_quota_complete (I : Instance) (e : DetailedExecution I)
    (critical : CriticalSchedule I.params I.critical initial e.ticks)
    (disabled : e.terminal.control=.disabled I.params.K) : GraphQuota I e.terminal.cash := by
  obtain ⟨component,es,c,w,query,accepted,count,kind,score,peaks⟩ :=
    critical_execution_complete I e critical
  have ceq : c=I.params.K := by rw [disabled] at count; exact count.symm
  have weq : w=e.terminal.cash := by
    have eq := state_of_control disabled
    rw [eq] at score
    simpa [marked,Control.isActive] using score.symm
  rw [ceq,weq] at accepted
  cases component with
  | markedLive =>
    obtain ⟨l,hl⟩ := kind
    rw [disabled] at hl
    cases l <;> simp [Live.control] at hl
  | markedNonloss => exact ⟨.quotaNonloss,es,trivial,⟨accepted.1,rfl⟩⟩
  | markedLoss => exact ⟨.quotaLoss,es,trivial,⟨accepted.1,rfl⟩⟩
  | quotaNonloss => exact False.elim query
  | quotaLoss => exact False.elim query

theorem graph_quota_sound (I : Instance) (gap : GaplessFrom I.first.O I.bars)
    (v : Int) (graph : GraphQuota I v) : ControllerQuota I v := by
  obtain ⟨component,es,query,accepted⟩ := graph
  obtain ⟨e,peaks,count,kind,score⟩ := accepted_physical_soundness I component gap es I.params.K v accepted
  cases component with
  | markedLive => exact False.elim query
  | markedNonloss => exact False.elim query
  | markedLoss => exact False.elim query
  | quotaNonloss => exact ⟨e,kind,score⟩
  | quotaLoss => exact ⟨e,kind,score⟩

theorem quota_brackets (I : Instance) (v : Int) (controller : ControllerQuota I v) :
    (∃ lo, GraphQuota I lo ∧ lo≤v) ∧ (∃ hi, GraphQuota I hi ∧ v≤hi) := by
  obtain ⟨e,disabled,score⟩ := controller
  obtain ⟨down,up,nd,nu,cashlo,cashhi,marklo,markhi,qlo,qhi⟩ := lemma_9_1 I e
  have cd := normalised_is_critical I e down I.floorPeak nd (instance_floor_spec I)
  have cu := normalised_is_critical I e up I.ceilPeak nu (instance_ceil_spec I)
  have gd := critical_quota_complete I down cd (qlo.mpr disabled)
  have gu := critical_quota_complete I up cu (qhi.mpr disabled)
  exact ⟨⟨down.terminal.cash,gd,by omega⟩,⟨up.terminal.cash,gu,by omega⟩⟩

end Weighted
end Ohlc
