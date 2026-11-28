import Ohlc.GraphVertexBits

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

def indexedVertices (I : Instance) (b : Nat) (C : Cache I) : BitWork (List Vertex) :=
  let raw := PrepareBit.verticesBits I C
  let filtered := filterBits I b C raw.value
  let unique := uniqueBits (wordBudget I b) filtered.value
  ⟨unique.value,raw.bitOperations+filtered.bitOperations+unique.bitOperations+12*wordBudget I b+32⟩

theorem raw_vertex_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (v : Vertex) (hv : v∈(PrepareBit.verticesBits I C).value) : VertexBound (N I) (2^b) v := by
  rw [PrepareBit.vertices_bits_value] at hv
  have fields := measured_vertex_fields I C v hv
  cases v with
  | boundary i l => exact ⟨fields.1,retained_bound I b fit l fields.2⟩
  | postLoss i z => change i<N I at fields; exact Nat.le_of_lt fields
  | terminal t => trivial

theorem indexed_vertices_value (I : Instance) (b : Nat) (C : Cache I) :
    (indexedVertices I b C).value=(verticesWork I C).value := by
  simp only [indexedVertices,unique_bits_value,filter_bits_value,PrepareBit.vertices_bits_value,verticesWork]

theorem indexed_vertices_agree (I : Instance) (b : Nat) (C : Cache I) :
    (indexedVertices I b C).value=Bridge.vertices I := by
  rw [indexed_vertices_value]
  exact vertices_work_agree I C

theorem indexed_vertex_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (v : Vertex) (hv : v∈(indexedVertices I b C).value) : VertexBound (N I) (2^b) v := by
  exact raw_vertex_bound I b fit C v (filter_bits_member I b C _ v (unique_bits_member _ _ v hv))

theorem indexed_vertices_length (I : Instance) (b : Nat) (C : Cache I) :
    (indexedVertices I b C).value.length≤32*(N I+1)^2 := by
  rw [indexed_vertices_agree]
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using Efficient.dimension_bound I

theorem raw_vertices_length (I : Instance) (C : Cache I) :
    (PrepareBit.verticesBits I C).value.length≤32*(N I+1)^2 := by
  rw [PrepareBit.vertices_bits_value,vertex_work_value,vertex_candidates_agree]
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using vertex_quadratic_bound I

theorem indexed_vertices_counter (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    (indexedVertices I b C).bitOperations≤
      (PrepareBit.verticesBits I C).bitOperations+
      60000*((PrepareBit.verticesBits I C).value.length+1)*(N I+1)*(wordBudget I b)^2+
      30000*((PrepareBit.verticesBits I C).value.length+1)^2*(wordBudget I b)^2+12*wordBudget I b+32 := by
  have all := raw_vertex_bound I b fit C
  have filtered := filter_bits_bound I b fit C _ all
  have allFiltered : ∀v∈(filterBits I b C (PrepareBit.verticesBits I C).value).value,VertexBound (N I) (2^b) v :=
    fun v hv => all v (filter_bits_member I b C _ v hv)
  have unique := unique_bits_bound I b _ allFiltered
  have length := filter_bits_length I b C (PrepareBit.verticesBits I C).value
  have squared := Nat.pow_le_pow_left (Nat.add_le_add_right length 1) 2
  have counted := Nat.mul_le_mul_right ((wordBudget I b)^2) (Nat.mul_le_mul_left 30000 squared)
  have uniqueCost := Nat.le_trans unique counted
  dsimp only [indexedVertices]
  omega

theorem scale_width_square (I : Instance) (b : Nat) (fit : InputFits I b) :
    (wordBudget I b)^2≤400*(combinedWidth I b)^2 := by
  have h := Nat.pow_le_pow_left (word_budget_linear I b fit) 2
  simpa only [Nat.mul_pow,Nat.reducePow] using h

theorem indexed_vertices_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) :
    (indexedVertices I b C).bitOperations≤20000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let A := N I+1
  let L := combinedWidth I b
  have positive : 0<A := by dsimp [A]; omega
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ positive
  have one4 : 1≤A^4 := Nat.one_le_pow _ _ positive
  have raw := raw_vertices_length I C
  have plus : (PrepareBit.verticesBits I C).value.length+1≤33*A^2 := by dsimp only [A] at one2 ⊢; omega
  have square := Nat.pow_le_pow_left plus 2
  have norm : (33*A^2)^2=1089*A^4 := by
    rw [Nat.mul_pow,←Nat.pow_mul]
  rw [norm] at square
  have width := scale_width_square I b fit
  have filter0 := Nat.mul_le_mul
    (Nat.mul_le_mul_right A (Nat.mul_le_mul_left 60000 plus)) width
  have filterEq : (60000*(33*A^2)*A)*(400*L^2)=792000000*A^3*L^2 := by
    have h := monomial_product 2 1 1980000 1 A
    simp only [Nat.pow_one,Nat.mul_one] at h
    calc
      _=((60000*33*400)*A^2*A)*L^2 := by ac_rfl
      _=792000000*A^3*L^2 := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.reduceMul,Nat.mul_assoc]
  change (60000*((PrepareBit.verticesBits I C).value.length+1)*A)*(wordBudget I b)^2≤_ at filter0
  rw [filterEq] at filter0
  have unique0 := Nat.mul_le_mul (Nat.mul_le_mul_left 30000 square) width
  have uniqueEq : (30000*(1089*A^4))*(400*L^2)=13068000000*A^4*L^2 := by
    calc
      _=(30000*1089*400)*A^4*L^2 := by ac_rfl
      _=_ := rfl
  rw [uniqueEq] at unique0
  have gen := vertex_generation_polynomial I b fit C
  have gen4 := Nat.mul_le_mul_right (L^2) (raise_degree positive 1920000000 2 4 (by decide))
  have fil4 := Nat.mul_le_mul_right (L^2) (raise_degree positive 792000000 3 4 (by decide))
  have ws := scale_width_square I b fit
  have control := square_controls _ (budget_positive I b)
  have full := indexed_vertices_counter I b fit C
  have Lpositive : 1≤L := by dsimp [L,combinedWidth]; have h := count_log_positive I; omega
  have Lsquare := square_controls L Lpositive
  have room := Nat.mul_le_mul_right (L^2) one4
  dsimp only [A,L] at *
  simp only [Nat.mul_assoc,Nat.mul_add,Nat.add_mul,Nat.one_mul] at gen gen4 fil4 filter0 unique0 room full ⊢
  omega

end GraphBit
end Ohlc
