import Ohlc.ArenaCodeLists

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

def signBits {q : Nat} (neg : Bool) (z : Int) : BitWork Int :=
  ⟨if neg then -z else z,4*fee q⟩

/-- Actual eager checker and actual measured finite-index searches. Cache and
    vertex inputs remain the preserved typed frontend values in this revision. -/
def compileBits (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) : BitWork (Transfer (globalWidth I b) vs.length) :=
  let checked := EagerBit.evaluateBits I C c pad e
  if allowed : checked.value.allowed=true then
    let legal := (evaluate_bits_legal I C c pad e).mp allowed
    let ef := edge_fields I C c pad e
    let s := lookupBits I b vs checked.value.origin (by
      rw [evaluate_bits_value,ef.1,agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal))
    let t := lookupBits I b vs checked.value.destination (by
      rw [evaluate_bits_value,ef.2.1,agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal))
    let signed := signBits (q:=globalWidth I b) neg checked.value.gain
    let wire := encodeIntegerBits (by have h:=global_large I b; omega) signed.value
      (generated_signed_fits I b fit C c pad neg e fields)
    ⟨.update (!(checked.value.units==0)) s.value t.value wire.value,
      checked.bitOperations+s.bitOperations+t.bitOperations+signed.bitOperations+wire.bitOperations+
        30*fee (globalWidth I b)⟩
  else ⟨.skip,checked.bitOperations+8*fee (globalWidth I b)⟩

theorem compile_bits_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) :
    (compileBits I b fit C c pad neg vs agree e fields).value=
      instruction I b fit C c pad neg vs agree e fields := by
  unfold compileBits instruction
  dsimp only [signBits,encodeIntegerBits,Bridge.sign]
  split <;> rfl

theorem compile_bits_scatter_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) (D : Scatter.Matrices vs.length) :
    transferValue D (compileBits I b fit C c pad neg vs agree e fields).value=
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value := by
  rw [compile_bits_value]
  exact instruction_value I b fit C c pad neg vs agree e fields D

theorem compile_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value)
    (fields : CodeFields I e) :
    (compileBits I b fit C c pad neg (indexedVertices I b C).value (indexed_vertices_agree I b C) e fields).bitOperations≤
      2000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have check := generated_checker_bit_bound I b fit C c pad e mem
  have feeBound := global_fee_linear I b
  have a : N I+1≤(N I+1)^2 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
  have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have checkScale := Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 400000000 a)
  have fixedScale := Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 640000000 one)
  unfold compileBits
  dsimp only
  split
  · rename_i allowed
    let legal := (evaluate_bits_legal I C c pad e).mp allowed
    let ef := edge_fields I C c pad e
    have sm : (EagerBit.evaluateBits I C c pad e).value.origin∈(indexedVertices I b C).value := by
      rw [evaluate_bits_value,ef.1,indexed_vertices_agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal)
    have tm : (EagerBit.evaluateBits I C c pad e).value.destination∈(indexedVertices I b C).value := by
      rw [evaluate_bits_value,ef.2.1,indexed_vertices_agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal)
    have sourceCost := indexed_lookup_polynomial I b fit C _ sm
    have targetCost := indexed_lookup_polynomial I b fit C _ tm
    dsimp only [signBits,encodeIntegerBits]
    simp only [Nat.mul_assoc] at checkScale fixedScale check sourceCost targetCost ⊢
    omega
  · simp only [Nat.mul_assoc] at checkScale fixedScale check ⊢
    omega

end Arena
end Ohlc
