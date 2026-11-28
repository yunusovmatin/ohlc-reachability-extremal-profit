import Ohlc.TotalClosure

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

def binaryWork {n : Nat} (A : Dense n) (t : Nat) : Work (Dense n) :=
  if h : t=0 then
    let identity := identityWork n
    ⟨identity.value,identity.charge+3⟩
  else
    let half := binaryWork A (t/2)
    let square := productWork half.value half.value
    if t%2=0 then ⟨square.value,half.charge+square.charge+12⟩ else
      let extra := productWork square.value A
      ⟨extra.value,half.charge+square.charge+extra.charge+12⟩
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binary_work_value {n : Nat} (A : Dense n) (t : Nat) :
    (binaryWork A t).value=(binaryPower A t).matrix := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [binaryWork,dif_pos rfl,binaryPower,dif_pos rfl]
      exact identity_work_value n
    · have half := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      rw [binaryWork,dif_neg zero,binaryPower,dif_neg zero]
      by_cases even : t%2=0
      · simp only [if_pos even,product_work_value,half]
      · simp only [if_neg even,product_work_value,half]

theorem binary_work_charge {n : Nat} (A : Dense n) (t : Nat) :
    (binaryWork A t).charge≤300*(n+1)^3*(binaryDepth t+1) := by
  have pos : 0<n+1 := by omega
  have one : 1≤(n+1)^3 := Nat.one_le_pow _ _ pos
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      have init := identity_work_charge n
      have lift := raise_degree pos 50 2 3 (by decide)
      rw [binaryWork,dif_pos rfl,binary_depth_zero]
      dsimp only
      simp only [Nat.zero_add,Nat.mul_one]
      omega
    · have half := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      have square := product_work_charge (binaryWork A (t/2)).value (binaryWork A (t/2)).value
      have extra := product_work_charge
        (productWork (binaryWork A (t/2)).value (binaryWork A (t/2)).value).value A
      rw [binaryWork,dif_neg zero,binary_depth_step t zero]
      dsimp only
      by_cases even : t%2=0
      · simp only [if_pos even]
        simp only [Nat.mul_add,Nat.mul_one] at half ⊢
        omega
      · simp only [if_neg even]
        simp only [Nat.mul_add,Nat.mul_one] at half ⊢
        omega

def resourceWork {n : Nat} (Z U : Dense n) (t : Nat) : Work (Dense n) :=
  if t=0 then ⟨Z,3⟩ else
    let left := productWork Z U
    let block := productWork left.value Z
    let result := binaryWork block.value t
    ⟨result.value,left.charge+block.charge+result.charge+5⟩

theorem resource_work_value {n : Nat} (Z U : Dense n) (t : Nat) :
    (resourceWork Z U t).value=exactResourceMinimum Z U t := by
  by_cases zero : t=0 <;> simp only [resourceWork,exactResourceMinimum,zero,if_true,if_false,
    binary_work_value,product_work_value]

theorem resource_work_zero {n : Nat} (Z U : Dense n) : (resourceWork Z U 0).value=Z ∧
    (resourceWork Z U 0).charge=3 := by simp [resourceWork]

theorem resource_work_charge {n : Nat} (Z U : Dense n) (t : Nat) :
    (resourceWork Z U t).charge≤600*(n+1)^3*(binaryDepth t+1) := by
  have pos : 0<n+1 := by omega
  have one : 1≤(n+1)^3 := Nat.one_le_pow _ _ pos
  by_cases zero : t=0
  · subst t; simp only [resourceWork,if_true,binary_depth_zero,Nat.zero_add,Nat.mul_one]; omega
  · have a := product_work_charge Z U
    have b := product_work_charge (productWork Z U).value Z
    have power := binary_work_charge (productWork (productWork Z U).value Z).value t
    dsimp only [resourceWork]
    rw [if_neg zero]
    simp only [Nat.mul_add,Nat.mul_one] at power ⊢
    simp only [Nat.mul_assoc] at power ⊢
    omega

end Total
end Ohlc
