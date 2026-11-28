import Ohlc.LoopCompletion

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Prepared
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length) (p : Prepared I b C c vs dim)

theorem finish_capacity : (finish I b fit C c pad neg vs agree dim p).1.heap.next<2^(globalWidth I b) := by
  have bound:=finish_next I b fit C c pad neg vs agree dim p
  have cap:=code_transfer_subtrace_capacity I b (candidatesBits I C c).value.length (actual_candidate_count I C c)
  omega

theorem finish_allocation_polynomial : (finish I b fit C c pad neg vs agree dim p).1.heap.allocatedWords≤
    167000*(N I+1)^5 := by
  let A:=N I+1
  have count:=actual_candidate_count I C c
  have size:=supplied_vertices_size I vs agree
  have one : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have up : A^2≤A^5 := Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide : 2≤5)
  have factor : 3*vs.length+23≤119*A^2 := by change vs.length≤32*A^2 at size; omega
  have prod:=Nat.mul_le_mul count factor
  have eq : (1401*A^3)*(119*A^2)=166719*A^5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using monomial_product 3 2 1401 119 A
  change (candidatesBits I C c).value.length*(3*vs.length+23)≤(1401*A^3)*(119*A^2) at prod
  rw [eq] at prod
  have raw:=finish_words I b fit C c pad neg vs agree dim p
  have front : 4*vs.length+6≤134*A^2 := by change vs.length≤32*A^2 at size; omega
  change (finish I b fit C c pad neg vs agree dim p).1.heap.allocatedWords≤167000*A^5
  omega

theorem finish_allocated_bits : (finish I b fit C c pad neg vs agree dim p).1.heap.allocatedWords*globalWidth I b≤
    13360000*(N I+1)^5*combinedWidth I b := by
  have both:=Nat.mul_le_mul (finish_allocation_polynomial I b fit C c pad neg vs agree dim p) (global_width_linear I b)
  have eq : (167000*(N I+1)^5)*(80*combinedWidth I b)=13360000*(N I+1)^5*combinedWidth I b := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^5) 80 (combinedWidth I b)]
    omega
  rw [eq] at both
  exact both

theorem finish_bit_bound : (finish I b fit C c pad neg vs agree dim p).2≤
    40000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let A:=N I+1
  let L:=combinedWidth I b
  have count:=actual_candidate_count I C c
  have size:=supplied_vertices_size I vs agree
  have one3 : 1≤A^3 := Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have up23 : A^2≤A^3 := Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide : 2≤3)
  have up35 : A^3≤A^5 := Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide : 3≤5)
  have factor : 111*(candidatesBits I C c).value.length+26*vs.length+52≤156395*A^3 := by
    change vs.length≤32*A^2 at size
    change (candidatesBits I C c).value.length≤1401*A^3 at count
    omega
  have storage:=Nat.mul_le_mul factor (global_fee_linear I b)
  have storageEq : (156395*A^3)*(16000000*L^2)=2502320000000*A^3*L^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm (A^3) 16000000 (L^2)]
    omega
  change (111*(candidatesBits I C c).value.length+26*vs.length+52)*fee (globalWidth I b)≤
    (156395*A^3)*(16000000*L^2) at storage
  rw [storageEq] at storage
  have looping:=Nat.mul_le_mul_right (26000000000*A^2*L^2) count
  have loopEq : (1401*A^3)*(26000000000*A^2*L^2)=36426000000000*A^5*L^2 := by
    have h:=congrArg (fun n=>n*L^2) (monomial_product 3 2 1401 26000000000 A)
    simpa only [Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] using h
  rw [loopEq] at looping
  have source:=padded_generation_polynomial I b fit C c
  have raising:=Nat.mul_le_mul_right (L^2) up35
  have first:=Nat.mul_le_mul_left 2502320000000 raising
  have second:=Nat.mul_le_mul_left 92160000000 raising
  have raw:=finish_raw_cost I b fit C c pad neg vs agree dim p
  dsimp only [A,L] at storage looping first second
  simp only [Nat.mul_assoc] at source raw storage looping first second ⊢
  omega

end Prepared
end Loop
end Ohlc
