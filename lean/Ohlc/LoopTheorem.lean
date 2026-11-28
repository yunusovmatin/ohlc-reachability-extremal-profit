import Ohlc.LoopComplexity

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Execute
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)

def execute : Cursor I b C c × Nat :=
  let dim:=global_dimension I b vs.length (supplied_vertices_size I vs agree)
  let p:=prepare I b fit C c vs dim
  finish I b fit C c pad neg vs agree dim p

theorem execute_state_eq : (execute I b fit C c pad neg vs agree).1=
    (finish I b fit C c pad neg vs agree
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))
      (prepare I b fit C c vs (global_dimension I b vs.length (supplied_vertices_size I vs agree)))).1 :=
  congrArg Prod.fst (execute.eq_def I b fit C c pad neg vs agree)

theorem execute_cost_eq : (execute I b fit C c pad neg vs agree).2=
    (finish I b fit C c pad neg vs agree
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))
      (prepare I b fit C c vs (global_dimension I b vs.length (supplied_vertices_size I vs agree)))).2 :=
  congrArg Prod.snd (execute.eq_def I b fit C c pad neg vs agree)

theorem execute_matrix_rep : PairRep (execute I b fit C c pad neg vs agree).1.heap
    (execute I b fit C c pad neg vs agree).1.refs
    (global_dimension I b vs.length (supplied_vertices_size I vs agree))
    (GraphBit.scatterPreparation I b C c pad neg vs agree).value := by
  exact cursor_rep_eq _ _ _ _ (execute_state_eq I b fit C c pad neg vs agree)
    (finish_semantics I b fit C c pad neg vs agree _ _)

theorem execute_decoded_matrices :
    matrixValue (execute I b fit C c pad neg vs agree).1.heap (execute I b fit C c pad neg vs agree).1.refs.zero
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))=
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value.zero ∧
    matrixValue (execute I b fit C c pad neg vs agree).1.heap (execute I b fit C c pad neg vs agree).1.refs.one
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))=
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value.one :=
  pair_decoded _ _ _ _ (execute_matrix_rep I b fit C c pad neg vs agree)

theorem execute_empty : (execute I b fit C c pad neg vs agree).1.ptr=zeroWord (globalWidth I b) ∧
    (execute I b fit C c pad neg vs agree).1.remaining=0 := by
  have result:=finish_empty I b fit C c pad neg vs agree
    (global_dimension I b vs.length (supplied_vertices_size I vs agree))
    (prepare I b fit C c vs (global_dimension I b vs.length (supplied_vertices_size I vs agree)))
  have eq:=execute_state_eq I b fit C c pad neg vs agree
  exact ⟨(congrArg Cursor.ptr eq).trans result.1,(congrArg Cursor.remaining eq).trans result.2⟩

theorem execute_next : (execute I b fit C c pad neg vs agree).1.heap.next≤4+4*(candidatesBits I C c).value.length := by
  have eq:=congrArg Heap.next (congrArg Cursor.heap (execute_state_eq I b fit C c pad neg vs agree))
  exact Nat.le_trans (Nat.le_of_eq eq) (finish_next I b fit C c pad neg vs agree _ _)

theorem execute_capacity : (execute I b fit C c pad neg vs agree).1.heap.next<2^(globalWidth I b) := by
  have eq:=congrArg Heap.next (congrArg Cursor.heap (execute_state_eq I b fit C c pad neg vs agree))
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq eq) (finish_capacity I b fit C c pad neg vs agree _ _)

theorem execute_words : (execute I b fit C c pad neg vs agree).1.heap.allocatedWords≤
    4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23) := by
  have eq:=congrArg Heap.allocatedWords (congrArg Cursor.heap (execute_state_eq I b fit C c pad neg vs agree))
  exact Nat.le_trans (Nat.le_of_eq eq) (finish_words I b fit C c pad neg vs agree _ _)

theorem execute_bit_bound : (execute I b fit C c pad neg vs agree).2≤
    40000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  exact Nat.le_trans (Nat.le_of_eq (execute_cost_eq I b fit C c pad neg vs agree))
    (finish_bit_bound I b fit C c pad neg vs agree _ _)

theorem execute_allocation_bound : (execute I b fit C c pad neg vs agree).1.heap.allocatedWords≤
    167000*(N I+1)^5 := by
  have eq:=congrArg Heap.allocatedWords (congrArg Cursor.heap (execute_state_eq I b fit C c pad neg vs agree))
  exact Nat.le_trans (Nat.le_of_eq eq) (finish_allocation_polynomial I b fit C c pad neg vs agree _ _)

theorem execute_allocated_bits : (execute I b fit C c pad neg vs agree).1.heap.allocatedWords*globalWidth I b≤
    13360000*(N I+1)^5*combinedWidth I b := by
  have both:=Nat.mul_le_mul (execute_allocation_bound I b fit C c pad neg vs agree) (global_width_linear I b)
  have eq : (167000*(N I+1)^5)*(80*combinedWidth I b)=13360000*(N I+1)^5*combinedWidth I b := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^5) 80 (combinedWidth I b)]
    omega
  rw [eq] at both
  exact both

theorem execute_preserves_initial_objects :
    Extension (prepare I b fit C c vs (global_dimension I b vs.length (supplied_vertices_size I vs agree))).state.heap
      (execute I b fit C c pad neg vs agree).1.heap :=
  extension_right_eq _ _ _ (congrArg Cursor.heap (execute_state_eq I b fit C c pad neg vs agree))
    (finish_extension I b fit C c pad neg vs agree _ _)

theorem execute_live_matrix_references :
    (execute I b fit C c pad neg vs agree).1.refs.zero.val<(execute I b fit C c pad neg vs agree).1.heap.next ∧
    (execute I b fit C c pad neg vs agree).1.refs.one.val<(execute I b fit C c pad neg vs agree).1.heap.next :=
  ⟨(execute_matrix_rep I b fit C c pad neg vs agree).zero.live,
    (execute_matrix_rep I b fit C c pad neg vs agree).one.live⟩

/-- Scoped end-to-end result. It does not construct an arena cache/vertex list,
    a PreparedQuery record, or perform matrix powering. -/
theorem stored_candidate_loop :
    PairRep (execute I b fit C c pad neg vs agree).1.heap (execute I b fit C c pad neg vs agree).1.refs
      (global_dimension I b vs.length (supplied_vertices_size I vs agree))
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value ∧
    (execute I b fit C c pad neg vs agree).1.ptr=zeroWord (globalWidth I b) ∧
    (execute I b fit C c pad neg vs agree).1.remaining=0 ∧
    (execute I b fit C c pad neg vs agree).1.heap.next<2^(globalWidth I b) ∧
    (execute I b fit C c pad neg vs agree).1.heap.allocatedWords≤
      4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23) ∧
    (execute I b fit C c pad neg vs agree).2≤40000000000000*(N I+1)^5*(combinedWidth I b)^2 :=
  ⟨execute_matrix_rep I b fit C c pad neg vs agree,(execute_empty I b fit C c pad neg vs agree).1,
    (execute_empty I b fit C c pad neg vs agree).2,execute_capacity I b fit C c pad neg vs agree,
    execute_words I b fit C c pad neg vs agree,execute_bit_bound I b fit C c pad neg vs agree⟩

end Execute
end Loop
end Ohlc
