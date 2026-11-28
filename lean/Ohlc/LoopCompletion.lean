import Ohlc.LoopPreparation

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem consume_count_eq (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (k j : Nat) (s : Cursor I b C c)
    (hk : k≤s.remaining) (hj : j≤s.remaining) (cost : Nat) (eq : k=j) :
    consume I b fit C c pad neg vs agree dim k s hk cost=
      consume I b fit C c pad neg vs agree dim j s hj cost := by cases eq; rfl

theorem consume_all (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (es : List Code) (s : Cursor I b C c)
    (length : es.length=s.remaining) (cost : Nat) (D : Scatter.Matrices vs.length)
    (matrices : PairRep s.heap s.refs dim D) (codes : CodesRep s.heap (global_large I b) s.ptr es) :
    PairRep (consume I b fit C c pad neg vs agree dim s.remaining s (Nat.le_refl _) cost).1.heap
      (consume I b fit C c pad neg vs agree dim s.remaining s (Nat.le_refl _) cost).1.refs dim
      (GraphBit.scatterLoop I b C c pad neg vs agree es D).value ∧
    (consume I b fit C c pad neg vs agree dim s.remaining s (Nat.le_refl _) cost).1.ptr=zeroWord (globalWidth I b) ∧
    (consume I b fit C c pad neg vs agree dim s.remaining s (Nat.le_refl _) cost).1.remaining=0 := by
  have complete:=consume_full I b fit C c pad neg vs agree dim es s length cost D matrices codes
  have eq:=congrArg Prod.fst (consume_count_eq I b fit C c pad neg vs agree dim s.remaining es.length s
    (Nat.le_refl _) (by omega) cost length.symm)
  exact ⟨cursor_rep_eq _ _ dim _ eq complete.1,(congrArg Cursor.ptr eq).trans complete.2.1,
    (congrArg Cursor.remaining eq).trans complete.2.2⟩

theorem original_preparation_loop (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (GraphBit.scatterPreparation I b C c pad neg vs agree).value=
      (GraphBit.scatterLoop I b C c pad neg vs agree (candidatesBits I C c).value (Scatter.empty vs.length)).value := rfl

section Prepared
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length) (p : Prepared I b C c vs dim)

def finish : Cursor I b C c × Nat :=
  consume I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost

theorem finish_semantics : PairRep (finish I b fit C c pad neg vs agree dim p).1.heap
    (finish I b fit C c pad neg vs agree dim p).1.refs dim
    (GraphBit.scatterPreparation I b C c pad neg vs agree).value := by
  have complete:=consume_all I b fit C c pad neg vs agree dim (candidatesBits I C c).value p.state
    p.remaining_eq.symm p.cost (Scatter.empty vs.length) p.matrix_rep p.code_rep
  exact pair_target_eq _ _ dim _ _ complete.1 (original_preparation_loop I b C c pad neg vs agree).symm

theorem finish_empty : (finish I b fit C c pad neg vs agree dim p).1.ptr=zeroWord (globalWidth I b) ∧
    (finish I b fit C c pad neg vs agree dim p).1.remaining=0 := by
  have complete:=consume_all I b fit C c pad neg vs agree dim (candidatesBits I C c).value p.state
    p.remaining_eq.symm p.cost (Scatter.empty vs.length) p.matrix_rep p.code_rep
  exact complete.2

theorem finish_extension : Extension p.state.heap (finish I b fit C c pad neg vs agree dim p).1.heap :=
  consume_extension I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost

theorem finish_next : (finish I b fit C c pad neg vs agree dim p).1.heap.next≤4+4*(candidatesBits I C c).value.length := by
  have bound:=consume_next I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finish I b fit C c pad neg vs agree dim p).1.heap.next≤p.state.heap.next+3*p.state.remaining at bound
  have rem:=p.remaining_eq; have start:=p.next_eq
  omega

theorem finish_words : (finish I b fit C c pad neg vs agree dim p).1.heap.allocatedWords≤
    4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23) := by
  have bound:=consume_words I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finish I b fit C c pad neg vs agree dim p).1.heap.allocatedWords≤p.state.heap.allocatedWords+p.state.remaining*(3*vs.length+12) at bound
  have rem:=p.remaining_eq; have start:=p.words_eq
  rw [rem,start] at bound
  simp only [Nat.mul_add,Nat.add_mul] at bound ⊢
  omega

theorem finish_raw_cost : (finish I b fit C c pad neg vs agree dim p).2≤
    (candidatesBits I C c).bitOperations+
    (111*(candidatesBits I C c).value.length+26*vs.length+52)*fee (globalWidth I b)+
    (candidatesBits I C c).value.length*(26000000000*(N I+1)^2*(combinedWidth I b)^2) := by
  have bound:=consume_cost I b fit C c pad neg vs agree dim p.state.remaining p.state (Nat.le_refl _) p.cost
  change (finish I b fit C c pad neg vs agree dim p).2≤p.cost+p.state.remaining*(26000000000*(N I+1)^2*(combinedWidth I b)^2)+4*fee (globalWidth I b) at bound
  have rem:=p.remaining_eq; have front:=p.raw_cost
  rw [rem] at bound
  simp only [Nat.add_mul] at front ⊢
  omega

end Prepared
end Loop
end Ohlc
