import Ohlc.OutputComponents

set_option autoImplicit false
namespace Ohlc
namespace Output
open Weighted Tropical

def markedMinimum (I : Instance) : Weight :=
  choose (componentMinimum I .markedLive) (choose (componentMinimum I .markedNonloss) (componentMinimum I .markedLoss))
def markedMaximum (I : Instance) : Weight :=
  maxChoose (componentMaximum I .markedLive) (maxChoose (componentMaximum I .markedNonloss) (componentMaximum I .markedLoss))
def quotaMinimum (I : Instance) : Weight := choose (componentMinimum I .quotaNonloss) (componentMinimum I .quotaLoss)
def quotaMaximum (I : Instance) : Weight := maxChoose (componentMaximum I .quotaNonloss) (componentMaximum I .quotaLoss)

theorem maximum_to_negated (a : Weight) (P : Int → Prop) (repr : RepresentsMaximum a P) :
    Represents (negate a) (fun z => P (-z)) := by
  cases a with
  | infinity => exact fun z hz => repr (-z) hz
  | finite v =>
    refine ⟨by simpa only [Int.neg_neg] using repr.1,?_⟩
    intro z hz
    have h := repr.2 (-z) hz
    omega

theorem maximum_choose_represents (a b : Weight) (P Q : Int → Prop)
    (ha : RepresentsMaximum a P) (hb : RepresentsMaximum b Q) :
    RepresentsMaximum (maxChoose a b) (fun z => P z ∨ Q z) :=
  represents_negated _ _ (represents_choose _ _ _ _ (maximum_to_negated a P ha) (maximum_to_negated b Q hb))

theorem graph_marked_iff (I : Instance) (w : Int) :
    GraphMarked I w ↔ ComponentSupport I .markedLive w ∨
      ComponentSupport I .markedNonloss w ∨ ComponentSupport I .markedLoss w := by
  constructor
  · rintro ⟨c,es,t,query,accepted⟩
    cases c with
    | markedLive => exact Or.inl ⟨es,t,accepted⟩
    | markedNonloss => exact Or.inr (Or.inl ⟨es,t,accepted⟩)
    | markedLoss => exact Or.inr (Or.inr ⟨es,t,accepted⟩)
    | quotaNonloss => exact False.elim query
    | quotaLoss => exact False.elim query
  · intro h
    rcases h with ⟨es,t,accepted⟩ | ⟨es,t,accepted⟩ | ⟨es,t,accepted⟩
    · exact ⟨.markedLive,es,t,trivial,accepted⟩
    · exact ⟨.markedNonloss,es,t,trivial,accepted⟩
    · exact ⟨.markedLoss,es,t,trivial,accepted⟩

theorem graph_quota_iff (I : Instance) (w : Int) :
    GraphQuota I w ↔ ComponentSupport I .quotaNonloss w ∨ ComponentSupport I .quotaLoss w := by
  constructor
  · rintro ⟨c,es,query,accepted⟩
    cases c with
    | markedLive => exact False.elim query
    | markedNonloss => exact False.elim query
    | markedLoss => exact False.elim query
    | quotaNonloss => exact Or.inl ⟨es,I.params.K,accepted⟩
    | quotaLoss => exact Or.inr ⟨es,I.params.K,accepted⟩
  · intro h
    rcases h with ⟨es,t,walk,accepted⟩ | ⟨es,t,walk,accepted⟩
    · change t=I.params.K at accepted
      subst t; exact ⟨.quotaNonloss,es,trivial,walk,rfl⟩
    · change t=I.params.K at accepted
      subst t; exact ⟨.quotaLoss,es,trivial,walk,rfl⟩

theorem marked_minimum_graph (I : Instance) : Represents (markedMinimum I) (GraphMarked I) := by
  have h := represents_choose _ _ _ _ (component_minimum_correct I .markedLive)
    (represents_choose _ _ _ _ (component_minimum_correct I .markedNonloss) (component_minimum_correct I .markedLoss))
  exact represents_congr _ _ _ (fun w => (graph_marked_iff I w).symm) h
theorem marked_maximum_graph (I : Instance) : RepresentsMaximum (markedMaximum I) (GraphMarked I) := by
  have h := maximum_choose_represents _ _ _ _ (component_maximum_correct I .markedLive)
    (maximum_choose_represents _ _ _ _ (component_maximum_correct I .markedNonloss) (component_maximum_correct I .markedLoss))
  exact maximum_congr _ _ _ (fun w => (graph_marked_iff I w).symm) h
theorem quota_minimum_graph (I : Instance) : Represents (quotaMinimum I) (GraphQuota I) :=
  represents_congr _ _ _ (fun w => (graph_quota_iff I w).symm)
    (represents_choose _ _ _ _ (component_minimum_correct I .quotaNonloss) (component_minimum_correct I .quotaLoss))
theorem quota_maximum_graph (I : Instance) : RepresentsMaximum (quotaMaximum I) (GraphQuota I) :=
  maximum_congr _ _ _ (fun w => (graph_quota_iff I w).symm)
    (maximum_choose_represents _ _ _ _ (component_maximum_correct I .quotaNonloss) (component_maximum_correct I .quotaLoss))

theorem lift_minimum (a : Weight) (C G : Int → Prop) (repr : Represents a G)
    (sound : ∀ w, G w → C w) (lower : ∀ w, C w → ∃ z, G z ∧ z≤w) : Represents a C := by
  cases a with
  | infinity =>
    intro w hw
    obtain ⟨z,hz,_⟩ := lower w hw
    exact repr z hz
  | finite v =>
    refine ⟨sound v repr.1,?_⟩
    intro w hw
    obtain ⟨z,hz,zw⟩ := lower w hw
    have vz := repr.2 z hz
    omega

theorem lift_maximum (a : Weight) (C G : Int → Prop) (repr : RepresentsMaximum a G)
    (sound : ∀ w, G w → C w) (upper : ∀ w, C w → ∃ z, G z ∧ w≤z) : RepresentsMaximum a C := by
  cases a with
  | infinity =>
    intro w hw
    obtain ⟨z,hz,_⟩ := upper w hw
    exact repr z hz
  | finite v =>
    refine ⟨sound v repr.1,?_⟩
    intro w hw
    obtain ⟨z,hz,wz⟩ := upper w hw
    have zv := repr.2 z hz
    omega

theorem marked_minimum_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (markedMinimum I) (ControllerMarked I) :=
  lift_minimum _ _ _ (marked_minimum_graph I) (graph_marked_sound I gap)
    (fun w hw => (marked_brackets I w hw).1)
theorem marked_maximum_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    RepresentsMaximum (markedMaximum I) (ControllerMarked I) :=
  lift_maximum _ _ _ (marked_maximum_graph I) (graph_marked_sound I gap)
    (fun w hw => (marked_brackets I w hw).2)
theorem quota_minimum_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (quotaMinimum I) (ControllerQuota I) :=
  lift_minimum _ _ _ (quota_minimum_graph I) (graph_quota_sound I gap)
    (fun w hw => (quota_brackets I w hw).1)
theorem quota_maximum_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    RepresentsMaximum (quotaMaximum I) (ControllerQuota I) :=
  lift_maximum _ _ _ (quota_maximum_graph I) (graph_quota_sound I gap)
    (fun w hw => (quota_brackets I w hw).2)

def quotaUnreachable (I : Instance) : Bool := decide (quotaMinimum I=.infinity)

theorem quota_unreachable_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    quotaUnreachable I=true ↔ ¬ ∃ w, ControllerQuota I w := by
  simp only [quotaUnreachable,decide_eq_true_eq]
  exact Bridge.represents_infinity _ _ (quota_minimum_correct I gap)

theorem marked_outputs_finite (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    (∃ lo, markedMinimum I=.finite lo) ∧ (∃ hi, markedMaximum I=.finite hi) := by
  obtain ⟨w,hw⟩ := (marked_support_nonempty I gap).1
  obtain ⟨lo,hlo,_,_⟩ := Bridge.minimum_bound _ _ (marked_minimum_correct I gap) w hw
  obtain ⟨hi,hhi,_,_⟩ := Bridge.maximum_bound _ _ (marked_maximum_correct I gap) w hw
  exact ⟨⟨lo,hlo⟩,⟨hi,hhi⟩⟩

/-- All four outputs use the efficient evaluator and describe actual controller objectives. -/
theorem all_outputs_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (markedMinimum I) (ControllerMarked I) ∧
    RepresentsMaximum (markedMaximum I) (ControllerMarked I) ∧
    Represents (quotaMinimum I) (ControllerQuota I) ∧
    RepresentsMaximum (quotaMaximum I) (ControllerQuota I) ∧
    (quotaUnreachable I=true ↔ ¬ ∃ w, ControllerQuota I w) ∧
    (∃ lo, markedMinimum I=.finite lo) ∧ (∃ hi, markedMaximum I=.finite hi) :=
  ⟨marked_minimum_correct I gap,marked_maximum_correct I gap,
    quota_minimum_correct I gap,quota_maximum_correct I gap,
    quota_unreachable_correct I gap,marked_outputs_finite I gap⟩

end Output
end Ohlc
