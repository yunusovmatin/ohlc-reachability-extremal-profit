import Ohlc.TropicalMatrix

set_option autoImplicit false

namespace Ohlc
namespace Tropical

abbrev Dense (n : Nat) := Vector (Vector Weight n) n

def entries {n : Nat} (A : Dense n) : Matrix n := fun i j => A[i][j]
def tabulate {n : Nat} (A : Matrix n) : Dense n :=
  Vector.ofFn (fun i => Vector.ofFn (fun j => A i j))

theorem entries_tabulate {n : Nat} (A : Matrix n) : entries (tabulate A)=A := by
  funext i j
  simp [entries,tabulate]

theorem tabulate_entries {n : Nat} (A : Dense n) : tabulate (entries A)=A := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp [tabulate,entries]

def denseIdentity (n : Nat) : Dense n := tabulate (identity n)
def denseProduct {n : Nat} (A B : Dense n) : Dense n :=
  tabulate (product (entries A) (entries B))
def denseMaxProduct {n : Nat} (A B : Dense n) : Dense n :=
  tabulate (maxProduct (entries A) (entries B))
def denseNegate {n : Nat} (A : Dense n) : Dense n := tabulate (negateMatrix (entries A))

theorem entries_product {n : Nat} (A B : Dense n) :
    entries (denseProduct A B)=product (entries A) (entries B) := entries_tabulate _

theorem entries_negate {n : Nat} (A : Dense n) :
    entries (denseNegate A)=negateMatrix (entries A) := entries_tabulate _

def power {n : Nat} (A : Matrix n) : Nat → Matrix n
  | 0 => identity n
  | t+1 => product (power A t) A

theorem power_add {n : Nat} (A : Matrix n) (s t : Nat) :
    power A (s+t)=product (power A s) (power A t) := by
  induction t with
  | zero => exact (product_identity_right _).symm
  | succ t ih =>
    change product (power A (s+t)) A=product (power A s) (product (power A t) A)
    rw [ih,product_assoc]

def maxPower {n : Nat} (A : Matrix n) : Nat → Matrix n
  | 0 => identity n
  | t+1 => maxProduct (maxPower A t) A

theorem max_power_duality {n : Nat} (A : Matrix n) (t : Nat) :
    maxPower A t=negateMatrix (power (negateMatrix A) t) := by
  induction t with
  | zero => exact (negate_identity n).symm
  | succ t ih => simp only [maxPower,ih,maxProduct,negate_matrix_involution,power]

structure PowerResult (n : Nat) where
  matrix : Dense n
  products : Nat

/-- Materialises each matrix product; recursion is on the binary quotient. -/
def binaryPower {n : Nat} (A : Dense n) (t : Nat) : PowerResult n :=
  if h : t=0 then ⟨denseIdentity n,0⟩ else
    let half := binaryPower A (t/2)
    let square := denseProduct half.matrix half.matrix
    if t%2=0 then ⟨square,half.products+1⟩
    else ⟨denseProduct square A,half.products+2⟩
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def binaryDepth (t : Nat) : Nat :=
  if h : t=0 then 0 else binaryDepth (t/2)+1
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binary_power_correct {n : Nat} (A : Dense n) (t : Nat) :
    entries (binaryPower A t).matrix=power (entries A) t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t
      rw [binaryPower,dif_pos rfl]
      exact entries_tabulate (identity n)
    · have hsmall : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have half := ih (t/2) hsmall
      rw [binaryPower,dif_neg h0]
      dsimp only
      by_cases even : t%2=0
      · simp only [if_pos even,entries_product,half]
        rw [← power_add]
        congr 1
        omega
      · simp only [if_neg even,entries_product,half]
        rw [← power_add]
        change power (entries A) (t/2+t/2+1)=power (entries A) t
        congr 1
        have hr := Nat.mod_lt t (by decide : 0<2)
        omega

theorem binary_product_count {n : Nat} (A : Dense n) (t : Nat) :
    (binaryPower A t).products≤2*binaryDepth t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t; rw [binaryPower,dif_pos rfl,binaryDepth,dif_pos rfl]; exact Nat.le_refl 0
    · have hsmall : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have half := ih (t/2) hsmall
      rw [binaryPower,dif_neg h0,binaryDepth,dif_neg h0]
      dsimp only
      split
      · change (binaryPower A (t/2)).products+1≤2*(binaryDepth (t/2)+1)
        omega
      · change (binaryPower A (t/2)).products+2≤2*(binaryDepth (t/2)+1)
        omega

theorem binary_depth_zero : binaryDepth 0=0 := by rw [binaryDepth,dif_pos rfl]

theorem binary_depth_step (t : Nat) (h : t≠0) :
    binaryDepth t=binaryDepth (t/2)+1 := by rw [binaryDepth,dif_neg h]

theorem binary_depth_log (t : Nat) :
    binaryDepth t=if t=0 then 0 else Nat.log2 t+1 := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t; rw [binary_depth_zero]; rfl
    · rw [binary_depth_step t h0,if_neg h0]
      by_cases h2 : 2≤t
      · have hsmall : t/2<t := Nat.div_lt_self (by omega) (by decide)
        have hq : t/2≠0 := by omega
        rw [ih (t/2) hsmall,if_neg hq,Nat.log2_def t,if_pos h2]
      · have he : t=1 := by omega
        subst t
        change binaryDepth 0+1=Nat.log2 1+1
        rw [binary_depth_zero]
        rfl

theorem binary_depth_mono {s t : Nat} (st : s≤t) : binaryDepth s≤binaryDepth t := by
  induction t using Nat.strongRecOn generalizing s with
  | ind t ih =>
    by_cases hs : s=0
    · subst s; rw [binary_depth_zero]; exact Nat.zero_le _
    · have ht : t≠0 := by omega
      have hsmall : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have hdiv : s/2≤t/2 := Nat.div_le_div_right st
      have h := ih (t/2) hsmall hdiv
      rw [binary_depth_step s hs,binary_depth_step t ht]
      omega

def binaryMaximum {n : Nat} (A : Dense n) (t : Nat) : PowerResult n :=
  let result := binaryPower (denseNegate A) t
  ⟨denseNegate result.matrix,result.products⟩

theorem binary_maximum_correct {n : Nat} (A : Dense n) (t : Nat) :
    entries (binaryMaximum A t).matrix=maxPower (entries A) t := by
  simp only [binaryMaximum,entries_negate,binary_power_correct,max_power_duality]

theorem binary_maximum_count {n : Nat} (A : Dense n) (t : Nat) :
    (binaryMaximum A t).products≤2*binaryDepth t :=
  binary_product_count (denseNegate A) t

/-- The T=0 selector deliberately returns the supplied zero-resource closure. -/
def exactResourceMinimum {n : Nat} (Z U : Dense n) (t : Nat) : Dense n :=
  if t=0 then Z else
    (binaryPower (denseProduct (denseProduct Z U) Z) t).matrix

def exactResourceMaximum {n : Nat} (Z U : Dense n) (t : Nat) : Dense n :=
  if t=0 then Z else
    (binaryMaximum (denseMaxProduct (denseMaxProduct Z U) Z) t).matrix

end Tropical
end Ohlc
