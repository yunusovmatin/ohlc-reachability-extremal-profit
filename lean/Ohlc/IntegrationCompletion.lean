import Ohlc.IntegrationPreparation
set_option autoImplicit false
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

section Finish
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
  (p : PreparedFrom I b C c vs dim H)

def finishFrom : Cursor I b C c × Nat :=
  consume I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost

theorem finish_from_semantics : PairRep (finishFrom I b fit C c pad neg vs agree dim H p).1.heap
    (finishFrom I b fit C c pad neg vs agree dim H p).1.refs dim
    (GraphBit.scatterPreparation I b C c pad neg vs agree).value := by
  have full:=consume_all I b fit C c pad neg vs agree dim (candidatesBits I C c).value p.state
    p.remaining_eq.symm p.cost (Scatter.empty vs.length) p.matrix_rep p.code_rep
  exact pair_target_eq _ _ dim _ _ full.1 (original_preparation_loop I b C c pad neg vs agree).symm

theorem finish_from_empty : (finishFrom I b fit C c pad neg vs agree dim H p).1.ptr=zeroWord (globalWidth I b) ∧
    (finishFrom I b fit C c pad neg vs agree dim H p).1.remaining=0 := by
  exact (consume_all I b fit C c pad neg vs agree dim (candidatesBits I C c).value p.state
    p.remaining_eq.symm p.cost (Scatter.empty vs.length) p.matrix_rep p.code_rep).2

theorem finish_from_extension : Extension H (finishFrom I b fit C c pad neg vs agree dim H p).1.heap :=
  @extension_trans (globalWidth I b) H p.state.heap (finishFrom I b fit C c pad neg vs agree dim H p).1.heap
    p.extended (consume_extension I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost)

theorem finish_from_codes : CodesRep (finishFrom I b fit C c pad neg vs agree dim H p).1.heap (global_large I b)
    p.state.ptr (candidatesBits I C c).value :=
  codes_rep_extension (consume_extension I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost)
    (global_large I b) _ _ p.code_rep

theorem finish_from_next : (finishFrom I b fit C c pad neg vs agree dim H p).1.heap.next≤
    H.next+3+4*(candidatesBits I C c).value.length := by
  have a:=consume_next I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finishFrom I b fit C c pad neg vs agree dim H p).1.heap.next≤p.state.heap.next+3*p.state.remaining at a
  rw [p.next_eq,p.remaining_eq] at a; omega

theorem finish_from_words : (finishFrom I b fit C c pad neg vs agree dim H p).1.heap.allocatedWords≤
    H.allocatedWords+4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23) := by
  have a:=consume_words I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finishFrom I b fit C c pad neg vs agree dim H p).1.heap.allocatedWords≤p.state.heap.allocatedWords+p.state.remaining*(3*vs.length+12) at a
  rw [p.words_eq,p.remaining_eq] at a
  simp only [Nat.mul_add,Nat.add_mul] at a ⊢; omega

theorem finish_from_raw_cost : (finishFrom I b fit C c pad neg vs agree dim H p).2≤
    (candidatesBits I C c).bitOperations+
    (111*(candidatesBits I C c).value.length+26*vs.length+68)*fee (globalWidth I b)+
    (candidatesBits I C c).value.length*(26000000000*(N I+1)^2*(combinedWidth I b)^2) := by
  have a:=consume_cost I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finishFrom I b fit C c pad neg vs agree dim H p).2≤p.cost+p.state.remaining*(26000000000*(N I+1)^2*(combinedWidth I b)^2)+4*fee (globalWidth I b) at a
  rw [p.remaining_eq] at a
  have pr:=p.raw_cost
  simp only [Nat.add_mul] at pr ⊢; omega

end Finish
end Integration
end Ohlc
