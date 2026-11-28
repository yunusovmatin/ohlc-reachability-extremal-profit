import Ohlc.LoopStepBound

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Measured spine traversal of the supplied vertex list. An extra copy of its
    charge covers the preserved storedEdge entry's implicit List.length read. -/
def vertexCount (q : Nat) : List Vertex → BitWork Nat
  | [] => ⟨0,2*fee q⟩
  | _::vs => let tail:=vertexCount q vs
             ⟨tail.value+1,tail.bitOperations+3*fee q⟩

theorem vertex_count_value (q : Nat) (vs : List Vertex) : (vertexCount q vs).value=vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => dsimp only [vertexCount]; rw [ih]; rfl

theorem vertex_count_charge (q : Nat) (vs : List Vertex) :
    (vertexCount q vs).bitOperations=(3*vs.length+2)*fee q := by
  induction vs with
  | nil => dsimp only [vertexCount,List.length_nil]
  | cons v vs ih =>
    dsimp only [vertexCount]; rw [ih]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul]
    omega

end Loop
end Ohlc
