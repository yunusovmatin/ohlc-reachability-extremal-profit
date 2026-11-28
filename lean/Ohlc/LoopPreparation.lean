import Ohlc.LoopInitialStage

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- The result and proved invariants of concrete code serialization and dense
    matrix initialization. Typed cache and vertices are explicit inputs. -/
structure Prepared (I : Instance) (b : Nat) (C : Cache I) (c : Component) (vs : List Vertex)
    (dim : Dimension (globalWidth I b) vs.length) where
  state : Cursor I b C c
  cost : Nat
  code_rep : CodesRep state.heap (global_large I b) state.ptr (candidatesBits I C c).value
  remaining_eq : state.remaining=(candidatesBits I C c).value.length
  matrix_rep : PairRep state.heap state.refs dim (Scatter.empty vs.length)
  next_eq : state.heap.next=4+(candidatesBits I C c).value.length
  words_eq : state.heap.allocatedWords=11*(candidatesBits I C c).value.length+4*vs.length+6
  raw_cost : cost≤(candidatesBits I C c).bitOperations+
    (111*(candidatesBits I C c).value.length+26*vs.length+48)*fee (globalWidth I b)

section Prepare
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component)
  (vs : List Vertex) (agree : vs=Bridge.vertices I) (dim : Dimension (globalWidth I b) vs.length)

/-- Every data stage is evaluated once and reused. The list length is measured;
    the candidate list is not converted to transfer instructions. -/
def prepare : Prepared I b C c vs dim :=
  let generated:=candidatesBits I C c
  let codes:=codeStage (emptyHeap (globalWidth I b)) (global_large I b) generated.value
    (actual_codes_fit I b fit C c) (actual_code_room I b C c)
  let vertices:=vertexCount (globalWidth I b) vs
  let count:=countCodes (globalWidth I b) generated.value
  let initial:=initialStage codes.result.heap dim (by
    have nc:=codes.next_eq
    have cap:=code_transfer_subtrace_capacity I b generated.value.length (actual_candidate_count I C c)
    change codes.result.heap.next=(emptyHeap (globalWidth I b)).next+generated.value.length at nc
    have base : (emptyHeap (globalWidth I b)).next=1 := rfl
    omega)
  let s : Cursor I b C c :=
    ⟨initial.result.heap,codes.result.value,initial.result.value,count.value,
      by
        have hi:=initial.next_eq
        have hc:=codes.next_eq
        have hl:=count_codes_value (globalWidth I b) generated.value
        have cap:=code_transfer_subtrace_capacity I b generated.value.length (actual_candidate_count I C c)
        change codes.result.heap.next=1+generated.value.length at hc
        change count.value=generated.value.length at hl
        omega,
      by
        refine ⟨generated.value,?_,?_,?_⟩
        · exact (count_codes_value _ _).symm
        · exact codes_rep_extension initial.extended (global_large I b) _ _ codes.represented
        · intro e mem; rw [candidates_bits_value] at mem; exact mem⟩
  ⟨s,generated.bitOperations+codes.result.bitOperations+count.bitOperations+2*vertices.bitOperations+initial.result.bitOperations+8*fee (globalWidth I b),
    codes_rep_extension initial.extended (global_large I b) _ _ codes.represented,
    count_codes_value _ _,initial.matrices,
    by
      have hi:=initial.next_eq; have hc:=codes.next_eq
      change codes.result.heap.next=1+generated.value.length at hc
      change initial.result.heap.next=4+generated.value.length
      omega,
    by
      have hi:=initial.words_eq; have hc:=codes.words_eq
      change codes.result.heap.allocatedWords=0+11*generated.value.length at hc
      change initial.result.heap.allocatedWords=11*generated.value.length+4*vs.length+6
      omega,
    by
      have hc:=codes.charge; have hi:=initial.charge
      have hv:=vertex_count_charge (globalWidth I b) vs
      change vertices.bitOperations=(3*vs.length+2)*fee (globalWidth I b) at hv
      have hl:=count_codes_charge (globalWidth I b) generated.value
      change count.bitOperations=(3*generated.value.length+2)*fee (globalWidth I b) at hl
      dsimp only [generated] at hc hl ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hc hi hl hv ⊢
      omega⟩

end Prepare
end Loop
end Ohlc
