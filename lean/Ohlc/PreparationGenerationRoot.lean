import Ohlc.PreparationVertexGenerator
import Ohlc.PreparationCacheRoot

set_option autoImplicit false
set_option maxRecDepth 2048
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

theorem product_reorder (a b x y : Nat) : (a*x)*(b*y)=(a*b)*y*x := by ac_rfl

theorem generator_factor_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    factor I b≤400000*(combinedWidth I b)^2 := by
  have square := Nat.pow_le_pow_left (word_budget_linear I b fit) 2
  rw [Nat.mul_pow] at square
  have scaled := Nat.mul_le_mul_left 1000 square
  simpa only [factor,Nat.reducePow,←Nat.mul_assoc,Nat.reduceMul] using scaled

theorem vertex_generation_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    (verticesBits I C).bitOperations≤1920000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have first := vertex_generation_bit_bound I b fit C
  have count := Nat.mul_le_mul_left (200*(C.size+1)) (critical_linear I C)
  rw [C.size_eq] at count first
  have normal : 200*(N I+1)*(24*(N I+1))=4800*(N I+1)^2 := by
    simpa only [Nat.pow_one] using monomial_product 1 1 200 24 (N I+1)
  rw [normal] at count
  simp only [Nat.mul_assoc] at count
  have both := Nat.mul_le_mul (generator_factor_bound I b fit) count
  have exactCost := Nat.le_trans first both
  have algebra : (400000*(combinedWidth I b)^2)*(4800*(N I+1)^2)=
      1920000000*(N I+1)^2*(combinedWidth I b)^2 := by
    rw [product_reorder]
  rw [algebra] at exactCost
  exact exactCost

theorem padded_generation_polynomial (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) :
    (candidatesBits I C c).bitOperations≤92160000000*(N I+1)^3*(combinedWidth I b)^2 := by
  have first := padded_generation_bit_bound I b fit C c
  have s := critical_linear I C
  have square := Nat.mul_le_mul s s
  have count := Nat.mul_le_mul_left (400*(C.size+1)) square
  rw [C.size_eq] at count first
  have normal : 400*(N I+1)*((24*(N I+1))*(24*(N I+1)))=230400*(N I+1)^3 := by
    have sq : (24*(N I+1))*(24*(N I+1))=576*(N I+1)^2 := by
      simpa only [Nat.pow_one,Nat.reduceMul] using monomial_product 1 1 24 24 (N I+1)
    rw [sq]
    simpa only [Nat.pow_one,Nat.reduceMul] using monomial_product 1 2 400 576 (N I+1)
  rw [normal] at count
  simp only [Nat.mul_assoc] at count
  have both := Nat.mul_le_mul (generator_factor_bound I b fit) count
  have exactCost := Nat.le_trans first both
  have algebra : (400000*(combinedWidth I b)^2)*(230400*(N I+1)^3)=
      92160000000*(N I+1)^3*(combinedWidth I b)^2 := by
    rw [product_reorder]
  rw [algebra] at exactCost
  exact exactCost

/-- This root covers construction only, before checking, indexing, or scatter. -/
theorem bit_construction_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (cacheBits I).value=(buildCache I).value ∧
    (verticesBits I (cacheBits I).value).value=(vertexWork I (buildCache I).value).value ∧
    (candidatesBits I (cacheBits I).value c).value=(candidatesWork I (buildCache I).value c).value ∧
    (cacheBits I).bitOperations≤8000000*(N I+1)*(combinedWidth I b)^2 ∧
    (verticesBits I (cacheBits I).value).bitOperations≤1920000000*(N I+1)^2*(combinedWidth I b)^2 ∧
    (candidatesBits I (cacheBits I).value c).bitOperations≤92160000000*(N I+1)^3*(combinedWidth I b)^2 := by
  have cacheEq := cache_bits_value I
  exact ⟨cacheEq, by rw [cacheEq]; exact vertices_bits_value I _,
    by rw [cacheEq]; exact candidates_bits_value I _ c,
    cache_bit_polynomial I b fit,
    vertex_generation_polynomial I b fit _,padded_generation_polynomial I b fit _ c⟩

end PrepareBit
end Ohlc
