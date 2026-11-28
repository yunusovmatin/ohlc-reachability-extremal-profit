import Ohlc.OutputAssembly
import Ohlc.BridgeRegression

set_option autoImplicit false
namespace Ohlc
namespace Output
open Weighted Tropical

theorem choose_absent (a b : Weight) : choose a b=.infinity ↔ a=.infinity ∧ b=.infinity := by
  cases a <;> cases b <;> simp [choose]

theorem empty_both_quota_classes (I : Instance) :
    quotaUnreachable I=true ↔ componentMinimum I .quotaNonloss=.infinity ∧ componentMinimum I .quotaLoss=.infinity := by
  simp only [quotaUnreachable,decide_eq_true_eq,quotaMinimum,choose_absent]

theorem quota_maximum_unreachable (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    quotaMaximum I=.infinity ↔ ¬ ∃ w, ControllerQuota I w :=
  Bridge.maximum_infinity _ _ (quota_maximum_correct I gap)

theorem no_entry_controller (I : Instance) (below : I.globalHigh<I.params.E) :
    (∀ w, ControllerMarked I w → w=0) ∧ ¬ ∃ w, ControllerQuota I w := by
  constructor
  · rintro w ⟨e,score⟩
    have zero := (below_entry_objectives I (DetailedExecution.forget I e) below).2.1
    change marked I.params e.finalPrice e.terminal=0 at zero
    omega
  · rintro ⟨w,e,disabled,cash⟩
    have notQuota := (below_entry_objectives I (DetailedExecution.forget I e) below).2.2
    exact notQuota disabled

theorem no_entry_outputs (I : Instance) (gap : GaplessFrom I.first.O I.bars)
    (below : I.globalHigh<I.params.E) :
    markedMinimum I=.finite 0 ∧ markedMaximum I=.finite 0 ∧
    quotaMinimum I=.infinity ∧ quotaMaximum I=.infinity ∧ quotaUnreachable I=true := by
  obtain ⟨allZero,empty⟩ := no_entry_controller I below
  have minimum := marked_minimum_correct I gap
  have maximum := marked_maximum_correct I gap
  obtain ⟨⟨lo,hlo⟩,⟨hi,hhi⟩⟩ := marked_outputs_finite I gap
  rw [hlo] at minimum
  rw [hhi] at maximum
  have lzero := allZero lo minimum.1
  have hzero := allZero hi maximum.1
  exact ⟨hlo.trans (congrArg Weight.finite lzero),hhi.trans (congrArg Weight.finite hzero),
    (Bridge.represents_infinity _ _ (quota_minimum_correct I gap)).mpr empty,
    (quota_maximum_unreachable I gap).mpr empty,(quota_unreachable_correct I gap).mpr empty⟩

theorem quota_one_live_uses_zero (I : Instance) (one : I.params.K=1) :
    componentMinimum I .markedLive=
      entries (Efficient.zero I .markedLive true false) (Bridge.sourceIndex I) (Bridge.terminalIndex I .markedLive) ∧
    componentMaximum I .markedLive=
      entries (Efficient.maxZero I .markedLive true) (Bridge.sourceIndex I) (Bridge.terminalIndex I .markedLive) := by
  simp only [componentMinimum,componentMaximum,budget,one,Nat.sub_self,
    Efficient.minimum,Efficient.maximum,exactResourceMinimum,exactResourceMaximum]
  exact ⟨rfl,rfl⟩

theorem marked_adjustment_once (I : Instance) (l : Live) :
    weight I (.marking l)=mark I.params (boundaryPrice I (N I)) l ∧
    weight I (.padding .live)=0 ∧ resource (.marking l)=0 := ⟨rfl,rfl,rfl⟩

theorem efficient_counterexample_regression :
    entries (Efficient.minimum Bridge.Regression.I .quotaLoss false 1)
      Bridge.Regression.start Bridge.Regression.finish=.finite (-3) ∧
    entries (Efficient.maximum Bridge.Regression.I .quotaLoss false 1)
      Bridge.Regression.start Bridge.Regression.finish=.finite (-1) ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  rw [Efficient.minimum_agrees,Efficient.maximum_agrees]
  exact ⟨Bridge.Regression.regression_minimum,Bridge.Regression.regression_maximum,Bridge.Regression.support4⟩

end Output
end Ohlc
