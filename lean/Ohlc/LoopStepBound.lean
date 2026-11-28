import Ohlc.LoopStepFacts

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem supplied_vertices_size (I : Instance) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    vs.length≤32*(N I+1)^2 := by
  rw [agree]
  simpa only [graphSize,Nat.pow_two] using Efficient.dimension_bound I

theorem supplied_compile_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (mem : e∈(candidatesWork I C c).value) (fields : CodeFields I e) :
    (compileBits I b fit C c pad neg vs agree e fields).bitOperations≤
      2000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have eq : vs=(indexedVertices I b C).value := agree.trans (indexed_vertices_agree I b C).symm
  cases eq
  exact compile_bits_bound I b fit C c pad neg e mem fields

theorem stored_step_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
    (room : H.next+3<2^(globalWidth I b))
    (mem : (readCodeNode H (global_large I b) ptr).value.1∈(candidatesWork I C c).value) :
    (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).bitOperations≤
      20000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have raw:=stored_edge_cost I b fit C c pad neg vs agree H refs dim ptr fields room
  have producer:=supplied_compile_bound I b fit C c pad neg vs agree _ mem fields
  have size:=supplied_vertices_size I vs agree
  have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have factor : 24*vs.length+158≤926*(N I+1)^2 := by omega
  have product:=Nat.mul_le_mul factor (global_fee_linear I b)
  have eq : (926*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=
      14816000000*(N I+1)^2*(combinedWidth I b)^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^2) 16000000 ((combinedWidth I b)^2)]
    omega
  rw [eq] at product
  simp only [Nat.mul_assoc] at producer product ⊢
  omega

theorem pair_decoded {q n : Nat} (H : Heap q) (refs : Matrices q) (dim : Dimension q n)
    (D : Scatter.Matrices n) (rep : PairRep H refs dim D) :
    matrixValue H refs.zero dim=D.zero ∧ matrixValue H refs.one dim=D.one :=
  ⟨matrix_rep_value H refs.zero dim D.zero rep.zero,matrix_rep_value H refs.one dim D.one rep.one⟩

end Loop
end Ohlc
