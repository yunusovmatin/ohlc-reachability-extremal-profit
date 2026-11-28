import Ohlc.BitWidths

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

structure BitWork (α : Type) where
  value : α
  bitOperations : Nat

def wordWidth : Weight → Nat
  | .infinity => 1
  | .finite z => 1+intWidth z

/-- Conservative schoolbook signed arithmetic/comparison/copy schedule. -/
def school (a b : Nat) : Nat := 8*(a+b+1)^2

def addBits (x y : Int) : BitWork Int := ⟨x+y,school (intWidth x) (intWidth y)⟩
def subBits (x y : Int) : BitWork Int := ⟨x-y,school (intWidth x) (intWidth y)⟩
def compareBits (x y : Int) : BitWork Bool := ⟨decide (x≤y),school (intWidth x) (intWidth y)⟩
def indexAddBits (x y : Nat) : BitWork Nat := ⟨x+y,school (natWidth x) (natWidth y)⟩
def halfBits (x : Nat) : BitWork Nat := ⟨x/2,4*(natWidth x+1)⟩
def parityBits (x : Nat) : BitWork Nat := ⟨x%2,4*(natWidth x+1)⟩
def chooseBits (a b : Weight) : BitWork Weight := ⟨choose a b,school (wordWidth a) (wordWidth b)⟩
def timesBits (a b : Weight) : BitWork Weight := ⟨times a b,school (wordWidth a) (wordWidth b)⟩
def negateBits (a : Weight) : BitWork Weight := ⟨negate a,school (wordWidth a) 1⟩
def readBits {n : Nat} (A : Dense n) (i j : Fin n) : BitWork Weight :=
  ⟨entries A i j,school (natWidth i.val+natWidth j.val+2) (wordWidth (entries A i j))⟩

theorem word_from_bound {m : Nat} {w : Weight} (h : Bounded m w) : wordWidth w≤natWidth m+2 := by
  cases w with
  | infinity => simp [wordWidth]
  | finite z =>
    have width := int_width_bounded h
    change 1+intWidth z≤natWidth m+2
    omega

theorem school_linear_bound (a b L : Nat) (positive : 1≤L) (ha : a≤L) (hb : b≤L) :
    school a b≤72*L^2 := by
  have size : a+b+1≤3*L := by omega
  have square := Nat.pow_le_pow_left size 2
  rw [Nat.mul_pow] at square
  unfold school
  have scaled := Nat.mul_le_mul_left 8 square
  simp only [Nat.reducePow,Nat.mul_assoc] at scaled ⊢
  omega

theorem school_read_bound (a b L : Nat) (positive : 1≤L) (sum : a+b+1≤4*L) :
    school a b≤128*L^2 := by
  have square := Nat.pow_le_pow_left sum 2
  rw [Nat.mul_pow] at square
  unfold school
  have scaled := Nat.mul_le_mul_left 8 square
  simp only [Nat.reducePow,Nat.mul_assoc] at scaled ⊢
  omega

theorem half_width_nonincreasing (x : Nat) : natWidth (halfBits x).value≤natWidth x :=
  nat_width_mono (Nat.div_le_self x 2)

theorem read_bits_bound {n m L : Nat} (A : Dense n) (bounded : MatrixBound m A)
    (data : natWidth m+2≤L) (address : natWidth n+1≤L) (i j : Fin n) :
    (readBits A i j).bitOperations≤128*L^2 := by
  have wi := nat_width_mono (Nat.le_of_lt i.isLt)
  have wj := nat_width_mono (Nat.le_of_lt j.isLt)
  have value := word_from_bound (bounded i j)
  dsimp only [readBits]
  apply school_read_bound
  · have p := nat_width_positive n; omega
  · omega

def dotBits {n : Nat} (A B : Dense n) (i j : Fin n) : List (Fin n) → BitWork Weight
  | [] => ⟨.infinity,1⟩
  | k::ks =>
    let left := readBits A i k
    let right := readBits B k j
    let term := timesBits left.value right.value
    let tail := dotBits A B i j ks
    let answer := chooseBits term.value tail.value
    ⟨answer.value,left.bitOperations+right.bitOperations+term.bitOperations+tail.bitOperations+
      answer.bitOperations+4*(natWidth n+1)^2⟩

theorem dot_bits_value {n : Nat} (A B : Dense n) (i j : Fin n) (xs : List (Fin n)) :
    (dotBits A B i j xs).value=(dotWork A B i j xs).value := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp only [dotBits,dotWork,readBits,readWork,timesBits,timesWork,chooseBits,chooseWork,ih]

theorem dot_bits_bound {n m r L : Nat} (A B : Dense n) (ha : MatrixBound m A)
    (hb : MatrixBound r B) (data : natWidth (m+r)+2≤L) (address : natWidth n+1≤L)
    (i j : Fin n) (xs : List (Fin n)) :
    (dotBits A B i j xs).bitOperations≤1000*(xs.length+1)*L^2 := by
  have pa := matrix_bound_mono (show m≤m+r by omega) ha
  have pb := matrix_bound_mono (show r≤m+r by omega) hb
  have positive : 1≤L := by have p := nat_width_positive n; omega
  have square := Nat.pow_le_pow_left address 2
  have one : 1≤L^2 := Nat.one_le_pow _ _ (by omega)
  induction xs with
  | nil => dsimp only [dotBits]; simp only [List.length_nil,Nat.zero_add,Nat.mul_one]; omega
  | cons k ks ih =>
    have left := read_bits_bound A pa data address i k
    have right := read_bits_bound B pb data address k j
    have av := word_from_bound (pa i k)
    have bv := word_from_bound (pb k j)
    have multiply := school_linear_bound (wordWidth (entries A i k)) (wordWidth (entries B k j)) L positive
      (by omega) (by omega)
    have tv := word_from_bound (times_bounded (ha i k) (hb k j))
    have tail := dot_operands_bounded A B ha hb i j ks
    rw [←dot_bits_value] at tail
    have tailWidth := word_from_bound tail
    have select := school_linear_bound (wordWidth (times (entries A i k) (entries B k j)))
      (wordWidth (dotBits A B i j ks).value) L positive (by omega) (by omega)
    dsimp only [dotBits]
    change (readBits A i k).bitOperations+(readBits B k j).bitOperations+
      school (wordWidth (entries A i k)) (wordWidth (entries B k j))+
      (dotBits A B i j ks).bitOperations+
      school (wordWidth (times (entries A i k) (entries B k j))) (wordWidth (dotBits A B i j ks).value)+
      4*(natWidth n+1)^2≤1000*((k::ks).length+1)*L^2
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at ih ⊢
    omega

end Bit
end Ohlc
