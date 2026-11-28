import Ohlc.TotalEvaluation

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

/-- Natural ceiling of the base-two logarithm; zero is harmless outside the
    positive domain. The next theorem verifies the least-power meaning. -/
def ceilLog2 (m : Nat) : Nat := if m≤1 then 0 else Nat.log2 (m-1)+1

theorem ceil_log2_characterisation (m : Nat) (positive : 0<m) :
    m≤2^(ceilLog2 m) ∧ ∀r,m≤2^r → ceilLog2 m≤r := by
  by_cases small : m≤1
  · have eq : m=1 := by omega
    subst m
    simp [ceilLog2]
  · have nonzero : m-1≠0 := by omega
    rw [ceilLog2,if_neg small]
    constructor
    · have upper := Nat.lt_log2_self (n:=m-1)
      omega
    · intro r hr
      have lower : m-1<2^r := by omega
      have log := (Nat.log2_lt nonzero).mpr lower
      omega

theorem ceil_log2_quota (P : Params) : ceilLog2 (P.K+1)=binaryDepth P.K := by
  have ne : P.K≠0 := by have h := P.quota_pos; omega
  have large : ¬P.K+1≤1 := by have h := P.quota_pos; omega
  rw [ceilLog2,if_neg large,Nat.add_sub_cancel,binary_depth_log,if_neg ne]

theorem end_to_end_arithmetic_bound (I : Instance) :
    (evaluateWork I).totalCharge≤2000000000*(N I+1)^6*ceilLog2 (I.params.K+1) := by
  rw [ceil_log2_quota]
  exact total_binary_depth_bound I

theorem measured_evaluator_exact (I : Instance) : (evaluateWork I).value=Preparation.evaluate I := by
  rw [evaluate_work_value,evaluate_front_value]

theorem measured_controller_outputs (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (evaluateWork I).value.markedLo (ControllerMarked I) ∧
    RepresentsMaximum (evaluateWork I).value.markedHi (ControllerMarked I) ∧
    Represents (evaluateWork I).value.quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (evaluateWork I).value.quotaHi (ControllerQuota I) ∧
    ((evaluateWork I).value.quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) := by
  rw [measured_evaluator_exact]
  exact Preparation.evaluate_correct I gap

theorem final_arithmetic_root (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    (evaluateWork I).totalCharge≤2000000000*(N I+1)^6*ceilLog2 (I.params.K+1) ∧
    (evaluateWork I).value=Preparation.evaluate I ∧
    Represents (evaluateWork I).value.markedLo (ControllerMarked I) ∧
    RepresentsMaximum (evaluateWork I).value.markedHi (ControllerMarked I) ∧
    Represents (evaluateWork I).value.quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (evaluateWork I).value.quotaHi (ControllerQuota I) ∧
    ((evaluateWork I).value.quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) :=
  ⟨end_to_end_arithmetic_bound I,measured_evaluator_exact I,measured_controller_outputs I gap⟩

theorem total_regression :
    (evaluateWork Bridge.Regression.I).value.quotaLo=Output.quotaMinimum Bridge.Regression.I ∧
    (evaluateWork Bridge.Regression.I).value.quotaHi=Output.quotaMaximum Bridge.Regression.I ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  rw [evaluate_work_value]
  exact front_regression

end Total
end Ohlc
