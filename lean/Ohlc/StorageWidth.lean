import Ohlc.StorageTransfers

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

/-- Separate segment and offset fields. This is not the preserved local cursor. -/
def globalWidth (I : Instance) (b : Nat) : Nat := 16*(combinedWidth I b+4)

theorem global_width_positive (I : Instance) (b : Nat) : 1≤globalWidth I b := by
  dsimp only [globalWidth]; omega

theorem global_width_linear (I : Instance) (b : Nat) :
    globalWidth I b≤80*combinedWidth I b := by
  have h := count_log_positive I
  dsimp only [globalWidth,combinedWidth]; omega

theorem global_width_covers_price (I : Instance) (b : Nat) : b+4≤globalWidth I b := by
  dsimp only [globalWidth,combinedWidth]; omega

theorem global_fee_linear (I : Instance) (b : Nat) :
    fee (globalWidth I b)≤16000000*(combinedWidth I b)^2 := by
  have h := count_log_positive I
  have w := global_width_linear I b
  have positive : 1≤combinedWidth I b := by dsimp only [combinedWidth]; omega
  have p : globalWidth I b+3≤83*combinedWidth I b := by omega
  have square := Nat.mul_le_mul p p
  have scaled := Nat.mul_le_mul_left 2048 square
  dsimp only [fee]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one,
    Nat.mul_assoc,Nat.mul_left_comm (combinedWidth I b) 83 (combinedWidth I b)] at scaled ⊢
  omega

theorem global_cubic_capacity (I : Instance) (b : Nat) :
    10000*(N I+1)^3<2^(globalWidth I b) := by
  have cube := Nat.pow_le_pow_left (count_power_bound I) 3
  have eq : (2^(countLog I))^3=2^(3*countLog I) := by
    rw [←Nat.pow_mul]; congr 1; omega
  rw [eq] at cube
  have small := Nat.mul_le_mul (show 10000≤16384 by decide) cube
  have power : 16384*2^(3*countLog I)=2^(3*countLog I+14) := by
    rw [Nat.pow_add]; change 16384*2^(3*countLog I)=2^(3*countLog I)*16384; omega
  rw [power] at small
  have e : 3*countLog I+15≤globalWidth I b := by dsimp only [globalWidth,combinedWidth]; omega
  have mono := Nat.pow_le_pow_right (by decide : 0<2) e
  have step : 2^(3*countLog I+14)<2^(3*countLog I+15) :=
    Nat.pow_lt_pow_right (by decide : 1<2) (by omega)
  omega

theorem global_dimension (I : Instance) (b : Nat) (n : Nat) (size : n≤32*(N I+1)^2) :
    Dimension (globalWidth I b) n := by
  have cap := global_cubic_capacity I b
  have a : 1≤N I+1 := by omega
  have square : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have cube : (N I+1)^2≤(N I+1)^3 := by
    have h := Nat.mul_le_mul_left ((N I+1)^2) a
    simpa only [Nat.mul_one,Nat.pow_succ] using h
  dsimp only [Dimension]
  omega

end Storage
end Ohlc
