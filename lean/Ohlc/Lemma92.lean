import Ohlc.GraphNormalisation

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def IsMinimum (P : Int → Prop) (v : Int) : Prop := P v ∧ ∀ w, P w → v≤w
def IsMaximum (P : Int → Prop) (v : Int) : Prop := P v ∧ ∀ w, P w → w≤v

theorem minimum_from_brackets (C G : Int → Prop)
    (sound : ∀ v, G v → C v) (lower : ∀ v, C v → ∃ w, G w ∧ w≤v) (v : Int) :
    IsMinimum C v ↔ IsMinimum G v := by
  constructor
  · intro h
    obtain ⟨w,hw,hlo⟩ := lower v h.1
    have hhi := h.2 w (sound w hw)
    have eq : w=v := by omega
    exact ⟨by simpa [eq] using hw,fun w hw => h.2 w (sound w hw)⟩
  · intro h
    refine ⟨sound v h.1,?_⟩
    intro w hw
    obtain ⟨x,hx,hlo⟩ := lower w hw
    have hhi := h.2 x hx
    omega

theorem maximum_from_brackets (C G : Int → Prop)
    (sound : ∀ v, G v → C v) (upper : ∀ v, C v → ∃ w, G w ∧ v≤w) (v : Int) :
    IsMaximum C v ↔ IsMaximum G v := by
  constructor
  · intro h
    obtain ⟨w,hw,hhi⟩ := upper v h.1
    have hlo := h.2 w (sound w hw)
    have eq : w=v := by omega
    exact ⟨by simpa [eq] using hw,fun w hw => h.2 w (sound w hw)⟩
  · intro h
    refine ⟨sound v h.1,?_⟩
    intro w hw
    obtain ⟨x,hx,hhi⟩ := upper w hw
    have hlo := h.2 x hx
    omega

theorem marked_minimum_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) (v : Int) :
    IsMinimum (ControllerMarked I) v ↔ IsMinimum (GraphMarked I) v :=
  minimum_from_brackets _ _ (graph_marked_sound I gap)
    (fun x hx => (marked_brackets I x hx).1) v

theorem marked_maximum_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) (v : Int) :
    IsMaximum (ControllerMarked I) v ↔ IsMaximum (GraphMarked I) v :=
  maximum_from_brackets _ _ (graph_marked_sound I gap)
    (fun x hx => (marked_brackets I x hx).2) v

theorem quota_minimum_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) (v : Int) :
    IsMinimum (ControllerQuota I) v ↔ IsMinimum (GraphQuota I) v :=
  minimum_from_brackets _ _ (graph_quota_sound I gap)
    (fun x hx => (quota_brackets I x hx).1) v

theorem quota_maximum_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) (v : Int) :
    IsMaximum (ControllerQuota I) v ↔ IsMaximum (GraphQuota I) v :=
  maximum_from_brackets _ _ (graph_quota_sound I gap)
    (fun x hx => (quota_brackets I x hx).2) v

theorem quota_reachability_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) :
    (∃ v, ControllerQuota I v) ↔ (∃ v, GraphQuota I v) := by
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h
    obtain ⟨lo,hlo,_⟩ := (quota_brackets I v hv).1
    exact ⟨lo,hlo⟩
  · intro h
    obtain ⟨v,hv⟩ := h
    exact ⟨v,graph_quota_sound I gap v hv⟩

theorem quota_unreachability_correspondence (I : Instance)
    (gap : GaplessFrom I.first.O I.bars) :
    (¬ ∃ v, ControllerQuota I v) ↔ (¬ ∃ v, GraphQuota I v) := by
  exact not_congr (quota_reachability_correspondence I gap)

theorem canonical_schedule (P : Params) (bs : List Candle) (p : Int) (s : State)
    (gap : GaplessFrom p bs) :
    ∃ qs q t, ScheduledRun P p s bs qs q t := by
  induction bs generalizing p s with
  | nil => exact ⟨[],p,s,.nil _ _⟩
  | cons b bs ih =>
    let path := canonicalCandlePath b
    obtain ⟨qs,q,t,run⟩ := ih b.C (runTicks P s path.ticks) gap.2
    exact ⟨path.ticks::qs,q,t,.cons gap.1 path run⟩

theorem marked_support_nonempty (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    (∃ v, ControllerMarked I v) ∧ (∃ v, GraphMarked I v) := by
  obtain ⟨qs,q,t,run⟩ := canonical_schedule I.params I.bars I.first.O initial gap
  let e : DetailedExecution I := ⟨qs,q,t,run⟩
  have hc : ControllerMarked I (marked I.params q t) := ⟨e,rfl⟩
  obtain ⟨v,hv,_⟩ := (marked_brackets I _ hc).1
  exact ⟨⟨_,hc⟩,⟨v,hv⟩⟩

/-- Lemma 9.2: actual soundness, critical completeness, exact extrema and structural bounds. -/
theorem lemma_9_2 (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    (∀ component es c w, Accepted I component es c w →
      ∃ e : DetailedExecution I,
        schedulePeaks I.params initial e.ticks=walkPeaks es ∧
        e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
        objective I.params component e.finalPrice e.terminal=w) ∧
    (∀ e : DetailedExecution I, CriticalSchedule I.params I.critical initial e.ticks →
      ∃ component es c w, isMarked component ∧ Accepted I component es c w ∧
        e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
        marked I.params e.finalPrice e.terminal=w ∧
        walkPeaks es=schedulePeaks I.params initial e.ticks) ∧
    (∀ v, IsMinimum (ControllerMarked I) v ↔ IsMinimum (GraphMarked I) v) ∧
    (∀ v, IsMaximum (ControllerMarked I) v ↔ IsMaximum (GraphMarked I) v) ∧
    (∀ v, IsMinimum (ControllerQuota I) v ↔ IsMinimum (GraphQuota I) v) ∧
    (∀ v, IsMaximum (ControllerQuota I) v ↔ IsMaximum (GraphQuota I) v) ∧
    ((¬ ∃ v, ControllerQuota I v) ↔ (¬ ∃ v, GraphQuota I v)) ∧
    (∀ v es w, PhysicalWalk I v es v 0 w → es=[]) ∧
    (∀ v, vertexValid I v → v∈vertexCandidates I) ∧
    (∀ e, PhysicalEdge I e → e∈edgeCandidates I) ∧
    (vertexCandidates I).length≤32*((N I+1)*(N I+1)) ∧
    (edgeCandidates I).length≤1400*((N I+1)*((N I+1)*(N I+1))) := by
  exact ⟨(fun component => accepted_physical_soundness I component gap),
    critical_execution_complete I,
    marked_minimum_correspondence I gap,marked_maximum_correspondence I gap,
    quota_minimum_correspondence I gap,quota_maximum_correspondence I gap,
    quota_unreachability_correspondence I gap,
    fun v es w walk => zero_resource_acyclic I (PhysicalEdge I) walk,
    valid_vertex_finite I,physical_edge_finite I,
    vertex_quadratic_bound I,edge_cubic_bound I⟩

end Weighted
end Ohlc
