import Ohlc.TotalQuery

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

def maxWork (a b : Weight) : Work Weight :=
  let left := negateWork a
  let right := negateWork b
  let chosen := chooseWork left.value right.value
  let answer := negateWork chosen.value
  ⟨answer.value,left.charge+right.charge+chosen.charge+answer.charge+2⟩

theorem max_work_value (a b : Weight) : (maxWork a b).value=maxChoose a b := rfl
theorem max_work_charge (a b : Weight) : (maxWork a b).charge=34 := rfl

def infinityWork : Weight → Work Bool
  | .infinity => ⟨true,2⟩
  | .finite _ => ⟨false,2⟩

theorem infinity_work_value (w : Weight) : (infinityWork w).value=decide (w=.infinity) := by
  cases w <;> rfl

theorem infinity_work_charge (w : Weight) : (infinityWork w).charge=2 := by cases w <;> rfl

def evaluateWork (I : Instance) : Measured Scatter.Results :=
  let cache := buildCache I
  let a := queryWork I cache.value .markedLive false
  let b := queryWork I cache.value .markedNonloss false
  let c := queryWork I cache.value .markedLoss false
  let d := queryWork I cache.value .markedLive true
  let e := queryWork I cache.value .markedNonloss true
  let f := queryWork I cache.value .markedLoss true
  let g := queryWork I cache.value .quotaNonloss false
  let h := queryWork I cache.value .quotaLoss false
  let i := queryWork I cache.value .quotaNonloss true
  let j := queryWork I cache.value .quotaLoss true
  let lowTail := chooseWork b.value c.value
  let markedLow := chooseWork a.value lowTail.value
  let highTail := maxWork e.value f.value
  let markedHigh := maxWork d.value highTail.value
  let quotaLow := chooseWork g.value h.value
  let quotaHigh := maxWork i.value j.value
  let absent := infinityWork quotaLow.value
  ⟨⟨markedLow.value,markedHigh.value,quotaLow.value,quotaHigh.value,absent.value⟩,
    cache.charge+a.totalCharge+b.totalCharge+c.totalCharge+d.totalCharge+e.totalCharge+
      f.totalCharge+g.totalCharge+h.totalCharge+i.totalCharge+j.totalCharge+
      lowTail.charge+markedLow.charge+highTail.charge+markedHigh.charge+
      quotaLow.charge+quotaHigh.charge+absent.charge+20⟩

theorem evaluate_work_value (I : Instance) : (evaluateWork I).value=(evaluateFront I).value := by
  simp only [evaluateWork,evaluateFront,query_work_value,chooseWork,max_work_value,infinity_work_value]

def queryExtra (I : Instance) (C : Cache I) (c : Component) (neg : Bool) : Nat :=
  let prepared := queryPreparation I C c true neg
  let quota := budgetWork I.params c
  let answer := scalarWork I c prepared.value quota.value
  let signed := if neg then negateWork answer.value else ⟨answer.value,1⟩
  quota.charge+answer.charge+signed.charge+4

theorem query_charge_split (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    (queryWork I C c neg).totalCharge=(queryFront I C c neg).preparationCharge+queryExtra I C c neg := by
  dsimp only [queryWork,queryFront,queryExtra]
  omega

theorem query_extra_charge (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    queryExtra I C c neg≤100000000*(N I+1)^6*binaryDepth I.params.K := by
  have total := query_work_charge I C c neg
  rw [query_charge_split] at total
  omega

theorem evaluate_charge_split (I : Instance) :
    (evaluateWork I).totalCharge=(evaluateFront I).preparationCharge+
      queryExtra I (buildCache I).value .markedLive false+
      queryExtra I (buildCache I).value .markedNonloss false+
      queryExtra I (buildCache I).value .markedLoss false+
      queryExtra I (buildCache I).value .markedLive true+
      queryExtra I (buildCache I).value .markedNonloss true+
      queryExtra I (buildCache I).value .markedLoss true+
      queryExtra I (buildCache I).value .quotaNonloss false+
      queryExtra I (buildCache I).value .quotaLoss false+
      queryExtra I (buildCache I).value .quotaNonloss true+
      queryExtra I (buildCache I).value .quotaLoss true+84 := by
  dsimp only [evaluateWork]
  simp only [chooseWork,max_work_charge,infinity_work_charge,query_charge_split]
  dsimp only [evaluateFront]
  omega

theorem total_binary_depth_bound (I : Instance) :
    (evaluateWork I).totalCharge≤2000000000*(N I+1)^6*binaryDepth I.params.K := by
  let C := (buildCache I).value
  let A := N I+1
  let depth := binaryDepth I.params.K
  have prep := evaluate_front_charge I
  have a := query_extra_charge I C .markedLive false
  have b := query_extra_charge I C .markedNonloss false
  have c := query_extra_charge I C .markedLoss false
  have d := query_extra_charge I C .markedLive true
  have e := query_extra_charge I C .markedNonloss true
  have f := query_extra_charge I C .markedLoss true
  have g := query_extra_charge I C .quotaNonloss false
  have h := query_extra_charge I C .quotaLoss false
  have i := query_extra_charge I C .quotaNonloss true
  have j := query_extra_charge I C .quotaLoss true
  have pos : 0<A := by dsimp [A]; omega
  have one : 1≤A^6 := Nat.one_le_pow _ _ pos
  have quota := quota_depth_positive I.params
  change 1≤depth at quota
  have lift := raise_degree pos 31000000 5 6 (by decide)
  have product := Nat.mul_le_mul_left (31000000*A^6) quota
  simp only [Nat.mul_one] at product
  have positive : 1≤A^6*depth := Nat.mul_le_mul one quota
  rw [evaluate_charge_split]
  dsimp only [C,A,depth] at *
  simp only [Nat.mul_assoc] at *
  omega

end Total
end Ohlc
