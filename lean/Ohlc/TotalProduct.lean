import Ohlc.TotalPrimitive

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

theorem coefficient_two (n k : Nat) : n*(n*k)=k*(n*n) := by ac_rfl
theorem coefficient_three (n k : Nat) : n*(n*(n*k))=k*(n*(n*n)) := by ac_rfl

def dotWork {n : Nat} (A B : Dense n) (i j : Fin n) : List (Fin n) → Work Weight
  | [] => ⟨.infinity,1⟩
  | k::ks =>
    let a := readWork A i k
    let b := readWork B k j
    let term := timesWork a.value b.value
    let tail := dotWork A B i j ks
    let answer := chooseWork term.value tail.value
    ⟨answer.value,a.charge+b.charge+term.charge+tail.charge+answer.charge+4⟩

theorem dot_work_value {n : Nat} (A B : Dense n) (i j : Fin n) (xs : List (Fin n)) :
    (dotWork A B i j xs).value=aggregate xs (fun k => times (entries A i k) (entries B k j)) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [dotWork,readWork,timesWork,chooseWork,aggregate,ih]

theorem dot_work_charge {n : Nat} (A B : Dense n) (i j : Fin n) (xs : List (Fin n)) :
    (dotWork A B i j xs).charge=30*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [dotWork,readWork,timesWork,chooseWork,ih,List.length_cons]; omega

def productWork {n : Nat} (A B : Dense n) : Work (Dense n) :=
  let indices := finWork n
  let result := matrixWork (fun i j => dotWork A B i j indices.value)
  ⟨result.value,indices.charge+result.charge+3⟩

theorem product_work_value {n : Nat} (A B : Dense n) :
    (productWork A B).value=denseProduct A B := by
  simp only [productWork,matrix_work_value,dot_work_value,fin_work_value,denseProduct,product]
  rfl

theorem product_work_charge {n : Nat} (A B : Dense n) :
    (productWork A B).charge≤100*(n+1)^3 := by
  have cells := matrix_work_charge (fun i j => dotWork A B i j (finWork n).value) (30*n+1)
    (fun i j => by rw [dot_work_charge,fin_work_length]; exact Nat.le_refl _)
  dsimp only [productWork]
  rw [fin_work_charge]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at cells ⊢
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one] at cells ⊢
  rw [coefficient_three n 30,coefficient_two n 9] at cells
  rw [coefficient_three n 100,coefficient_two n 100]
  omega

def identityWork (n : Nat) : Work (Dense n) :=
  matrixWork (fun i j => ⟨if i=j then .finite 0 else .infinity,3⟩)

theorem identity_work_value (n : Nat) : (identityWork n).value=denseIdentity n := by
  simp only [identityWork,matrix_work_value,denseIdentity,identity]
  rfl

theorem identity_work_charge (n : Nat) : (identityWork n).charge≤50*(n+1)^2 := by
  have bound := matrix_work_charge
    (fun i j : Fin n => (⟨if i=j then .finite 0 else .infinity,3⟩ : Work Weight)) 3
    (fun _ _ => Nat.le_refl _)
  dsimp only [identityWork]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at bound ⊢
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one] at bound ⊢
  rw [coefficient_two n 3,coefficient_two n 9] at bound
  rw [coefficient_two n 50]
  omega

def emptyWork (n : Nat) : Work (Dense n) := matrixWork (fun _ _ => ⟨.infinity,1⟩)

theorem empty_work_value (n : Nat) : (emptyWork n).value=tabulate (fun _ _ => .infinity) := by
  simp only [emptyWork,matrix_work_value]

theorem empty_work_charge (n : Nat) : (emptyWork n).charge≤50*(n+1)^2 := by
  have bound := matrix_work_charge (fun _ _ : Fin n => (⟨.infinity,1⟩ : Work Weight)) 1
    (fun _ _ => Nat.le_refl _)
  dsimp only [emptyWork]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at bound ⊢
  simp only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.mul_one] at bound ⊢
  rw [coefficient_two n 9] at bound
  rw [coefficient_two n 50]
  omega

end Total
end Ohlc
