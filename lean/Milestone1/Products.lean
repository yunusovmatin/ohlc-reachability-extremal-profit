import Milestone1.Materialise

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

def product {n : Nat} (q : Nat) (A B : Dense n) : BitWork (Dense n) :=
  let xs:=indices q n
  let result:=matrix q (fun i j=>dotBits A B i j xs.value)
  ⟨result.value,xs.bitOperations+result.bitOperations+cellFee q⟩

theorem product_value {n : Nat} (q : Nat) (A B : Dense n) :
    (product q A B).value=(productWork A B).value := by
  simp only [product,matrix_value,dot_bits_value,dot_work_value,indices_value,
    product_work_value,denseProduct,Tropical.product]
  rfl

theorem product_bound {n a b : Nat} (q : Nat) (A B : Dense n)
    (ha : MatrixBound a A) (hb : MatrixBound b B)
    (data : natWidth (a+b)+2≤q) (address : natWidth n+1≤q) :
    (product q A B).bitOperations≤6000*(n+1)^3*(q+1)^2 := by
  have square:=Nat.pow_le_pow_left (Nat.le_succ q) 2
  have dot : ∀i j,(dotBits A B i j (indices q n).value).bitOperations≤1000*(n+1)*(q+1)^2 := by
    intro i j
    have bound:=dot_bits_bound A B ha hb data address i j (indices q n).value
    rw [indices_length] at bound
    exact Nat.le_trans bound (Nat.mul_le_mul_left _ square)
  have width : ∀i j,wordWidth (dotBits A B i j (indices q n).value).value≤q := by
    intro i j
    have value:=dot_operands_bounded A B ha hb i j (indices q n).value
    rw [←dot_bits_value] at value
    exact Nat.le_trans (word_from_bound value) data
  have cells:=matrix_bound q (1000*(n+1)*(q+1)^2)
    (fun i j=>dotBits A B i j (indices q n).value) dot width
  change (n+1)*cellFee q+_+cellFee q≤_
  dsimp only [cellFee] at *
  grind

def empty (q n : Nat) : BitWork (Dense n) :=
  matrix q (fun _ _=>⟨.infinity,cellFee q⟩)

theorem empty_value (q n : Nat) : (empty q n).value=(emptyWork n).value := by
  simp only [empty,matrix_value,empty_work_value]

theorem empty_bound (q n : Nat) (positive : 1≤q) :
    (empty q n).bitOperations≤5000*(n+1)^2*(q+1)^2 := by
  have body:=matrix_bound q (cellFee q)
    (fun _ _ : Fin n=>(⟨.infinity,cellFee q⟩ : BitWork Weight))
    (fun _ _=>Nat.le_refl _) (fun _ _=>positive)
  change (matrix q _).bitOperations≤_
  dsimp only [cellFee] at *
  grind

def identity (q n : Nat) : BitWork (Dense n) :=
  matrix q (fun i j=>⟨if i=j then .finite 0 else .infinity,2*cellFee q⟩)

theorem identity_value (q n : Nat) : (identity q n).value=(identityWork n).value := by
  simp only [identity,matrix_value,identityWork,matrix_work_value]

theorem identity_bound (q n : Nat) (positive : 3≤q) :
    (identity q n).bitOperations≤5000*(n+1)^2*(q+1)^2 := by
  have widths : ∀i j : Fin n,wordWidth (if i=j then .finite 0 else .infinity)≤q := by
    intro i j
    split
    · have z:=int_width_of_magnitude 0 1 (by decide) (by decide)
      change 1+intWidth 0≤q
      omega
    · change 1≤q; omega
  have body:=matrix_bound q (2*cellFee q)
    (fun i j : Fin n=>(⟨if i=j then .finite 0 else .infinity,2*cellFee q⟩ : BitWork Weight))
    (fun _ _=>Nat.le_refl _) widths
  change (matrix q _).bitOperations≤_
  dsimp only [cellFee] at *
  grind

def read {n : Nat} (q : Nat) (A : Dense n) (i j : Fin n) : BitWork Weight :=
  let answer:=readBits A i j
  ⟨answer.value,answer.bitOperations+cellFee q⟩

theorem read_value {n : Nat} (q : Nat) (A : Dense n) (i j : Fin n) :
    (read q A i j).value=entries A i j := rfl

theorem read_bound {n m : Nat} (q : Nat) (A : Dense n) (ha : MatrixBound m A)
    (data : natWidth m+2≤q) (address : natWidth n+1≤q) (i j : Fin n) :
    (read q A i j).bitOperations≤256*(q+1)^2 := by
  have h:=read_bits_bound A ha data address i j
  have square:=Nat.pow_le_pow_left (Nat.le_succ q) 2
  have lift:=Nat.mul_le_mul_left 128 square
  change (readBits A i j).bitOperations+cellFee q≤_
  unfold cellFee
  grind

end NumericalBit
end Ohlc
