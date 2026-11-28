import Ohlc.TotalScalar

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

structure Measured (α : Type) where
  value : α
  totalCharge : Nat

def budgetWork (P : Params) : Component → Work Nat
  | .markedLive => ⟨P.K-1,3⟩
  | _ => ⟨P.K,2⟩

theorem budget_work_value (P : Params) (c : Component) : (budgetWork P c).value=budget P c := by
  cases c <;> rfl

theorem budget_work_charge (P : Params) (c : Component) : (budgetWork P c).charge≤3 := by
  cases c <;> simp [budgetWork]

theorem budget_le_quota (P : Params) (c : Component) : budget P c≤P.K := by
  cases c <;> simp [budget]

theorem quota_depth_positive (P : Params) : 1≤binaryDepth P.K := by
  have ne : P.K≠0 := by have h := P.quota_pos; omega
  rw [binary_depth_step _ ne]
  omega

def queryWork (I : Instance) (C : Cache I) (c : Component) (neg : Bool) : Measured Weight :=
  let prepared := queryPreparation I C c true neg
  let quota := budgetWork I.params c
  let answer := scalarWork I c prepared.value quota.value
  let signed := if neg then negateWork answer.value else ⟨answer.value,1⟩
  ⟨signed.value,prepared.charge+quota.charge+answer.charge+signed.charge+8⟩

theorem query_work_value (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    (queryWork I C c neg).value=(queryFront I C c neg).value := by
  simp only [queryWork,scalar_work_value,budget_work_value,queryFront]
  cases neg <;> rfl

theorem query_work_charge (I : Instance) (C : Cache I) (c : Component) (neg : Bool) :
    (queryWork I C c neg).totalCharge≤100000000*(N I+1)^6*binaryDepth I.params.K := by
  let q := (queryPreparation I C c true neg).value
  let A := N I+1
  let depth := binaryDepth I.params.K
  have pos : 0<A := by dsimp [A]; omega
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ pos
  have one6 : 1≤A^6 := Nat.one_le_pow _ _ pos
  have quota := quota_depth_positive I.params
  change 1≤depth at quota
  have preparation := query_preparation_charge I C c true neg
  have agreement : q.vertices=Bridge.vertices I := q.agrees
  have v : q.vertices.length≤32*A^2 := by
    rw [agreement]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,A] using Efficient.dimension_bound I
  have width : q.vertices.length+1≤33*A^2 := by omega
  have cube := Nat.pow_le_pow_left width 3
  have cube_eq : (33*A^2)^3=35937*A^6 := by
    rw [Nat.mul_pow,←Nat.pow_mul]
  rw [cube_eq] at cube
  have budget := budget_work_charge I.params c
  have bound := scalar_work_charge I c q (budgetWork I.params c).value
  have resource : binaryDepth (budgetWork I.params c).value+1≤2*depth := by
    have mono := binary_depth_mono (budget_le_quota I.params c)
    rw [budget_work_value]
    dsimp only [depth] at *
    omega
  have multiplied := Nat.mul_le_mul (Nat.mul_le_mul_left 1000 cube) resource
  have eq : (1000*(35937*A^6))*(2*depth)=71874000*(A^6*depth) := by
    simp only [Nat.mul_assoc]
    rw [Nat.mul_left_comm (A^6) 2 depth]
    omega
  rw [eq] at multiplied
  have preparation6 := raise_degree pos 3000000 5 6 (by decide)
  have lift := Nat.mul_le_mul_right (A^6) quota
  simp only [Nat.one_mul] at lift
  have large := Nat.mul_le_mul_left 3000000 lift
  rw [Nat.mul_comm depth (A^6)] at large
  have basepos : 1≤A^6*depth := Nat.mul_le_mul one6 quota
  have signed : (if neg then negateWork (scalarWork I c q (budgetWork I.params c).value).value
      else (⟨(scalarWork I c q (budgetWork I.params c).value).value,1⟩ : Work Weight)).charge≤8 := by
    cases neg <;> simp [negateWork]
  dsimp only [queryWork]
  change (queryPreparation I C c true neg).charge+(budgetWork I.params c).charge+
    (scalarWork I c q (budgetWork I.params c).value).charge+_+8≤100000000*A^6*depth
  change (queryPreparation I C c true neg).charge≤3000000*A^5 at preparation
  dsimp only [q] at signed
  simp only [Nat.mul_assoc] at large bound multiplied ⊢
  omega

end Total
end Ohlc
