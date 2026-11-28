import Ohlc.PreparedQuery

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

/-- This field deliberately excludes matrix closure and powering. -/
structure FrontResult (α : Type) where
  value : α
  preparationCharge : Nat

def queryFront (I : Instance) (C : Cache I) (c : Component) (neg : Bool) : FrontResult Weight :=
  let prepared := queryPreparation I C c true neg
  let answer := preparedScalar I c prepared.value (budget I.params c)
  ⟨if neg then negate answer else answer,prepared.charge+4⟩

theorem query_front_value (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    (queryFront I C c neg).value=
      if neg then Preparation.componentMaximum I C c else Preparation.componentMinimum I C c := by
  simp only [queryFront,query_preparation_scalar]
  cases neg <;> simp only [Bool.false_eq_true,Bool.true_eq,if_false,if_true,
    Preparation.componentMinimum,Preparation.componentMaximum,vertices_work_value]

theorem query_front_charge (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    (queryFront I C c neg).preparationCharge≤3000010*(N I+1)^5 := by
  have main := query_preparation_charge I C c true neg
  have pos : 0<N I+1 := by omega
  have one : 1≤(N I+1)^5 := Nat.one_le_pow _ _ pos
  dsimp only [queryFront]
  omega

/-- Uses the newly instrumented preparation for every actual component/sign.
    preparationCharge is NOT a total evaluator cost. -/
def evaluateFront (I : Instance) : FrontResult Scatter.Results :=
  let cache := buildCache I
  let a := queryFront I cache.value .markedLive false
  let b := queryFront I cache.value .markedNonloss false
  let c := queryFront I cache.value .markedLoss false
  let d := queryFront I cache.value .markedLive true
  let e := queryFront I cache.value .markedNonloss true
  let f := queryFront I cache.value .markedLoss true
  let g := queryFront I cache.value .quotaNonloss false
  let h := queryFront I cache.value .quotaLoss false
  let i := queryFront I cache.value .quotaNonloss true
  let j := queryFront I cache.value .quotaLoss true
  let ql := choose g.value h.value
  ⟨⟨choose a.value (choose b.value c.value),maxChoose d.value (maxChoose e.value f.value),
    ql,maxChoose i.value j.value,decide (ql=.infinity)⟩,
    cache.charge+a.preparationCharge+b.preparationCharge+c.preparationCharge+
    d.preparationCharge+e.preparationCharge+f.preparationCharge+g.preparationCharge+
    h.preparationCharge+i.preparationCharge+j.preparationCharge+64⟩

theorem evaluate_front_value (I : Instance) : (evaluateFront I).value=Preparation.evaluate I := by
  simp only [evaluateFront,Preparation.evaluate,query_front_value,if_false,if_true,
    Bool.false_eq_true,Bool.true_eq]

theorem evaluate_front_charge (I : Instance) :
    (evaluateFront I).preparationCharge≤31000000*(N I+1)^5 := by
  have cache := cache_charge I
  let C := (buildCache I).value
  have a := query_front_charge I C .markedLive false
  have b := query_front_charge I C .markedNonloss false
  have c := query_front_charge I C .markedLoss false
  have d := query_front_charge I C .markedLive true
  have e := query_front_charge I C .markedNonloss true
  have f := query_front_charge I C .markedLoss true
  have g := query_front_charge I C .quotaNonloss false
  have h := query_front_charge I C .quotaLoss false
  have i := query_front_charge I C .quotaNonloss true
  have j := query_front_charge I C .quotaLoss true
  have pos : 0<N I+1 := by omega
  have one : 1≤(N I+1)^5 := Nat.one_le_pow _ _ pos
  have lift := raise_degree pos 400 1 5 (by decide)
  simp only [Nat.pow_one] at lift
  dsimp only [evaluateFront]
  dsimp only [C] at a b c d e f g h i j
  omega

theorem evaluate_front_correct (I : Instance) (gap : GaplessFrom I.first.O I.bars) :
    Represents (evaluateFront I).value.markedLo (ControllerMarked I) ∧
    RepresentsMaximum (evaluateFront I).value.markedHi (ControllerMarked I) ∧
    Represents (evaluateFront I).value.quotaLo (ControllerQuota I) ∧
    RepresentsMaximum (evaluateFront I).value.quotaHi (ControllerQuota I) ∧
    ((evaluateFront I).value.quotaEmpty=true ↔ ¬∃w,ControllerQuota I w) := by
  rw [evaluate_front_value]
  exact Preparation.evaluate_correct I gap

theorem front_regression :
    (evaluateFront Bridge.Regression.I).value.quotaLo=Output.quotaMinimum Bridge.Regression.I ∧
    (evaluateFront Bridge.Regression.I).value.quotaHi=Output.quotaMaximum Bridge.Regression.I ∧
    Bridge.Support Bridge.Regression.I .quotaLoss false Bridge.Regression.start Bridge.Regression.finish 1 (-2) := by
  rw [evaluate_front_value]
  exact Preparation.preserved_regression

end Arithmetic
end Ohlc
