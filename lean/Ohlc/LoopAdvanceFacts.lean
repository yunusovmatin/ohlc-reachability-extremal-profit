import Ohlc.LoopCursor

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

section Advance
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length) (s : Cursor I b C c) (positive : 0<s.remaining)

theorem advance_heap : (advance I b fit C c pad neg vs agree dim s positive).1.heap=
    (storedEdge I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
      (cursor_read_fields s positive) (cursor_step_room s positive)).heap :=
  congrArg Cursor.heap (congrArg Prod.fst (advance.eq_1 I b fit C c pad neg vs agree dim s positive))

theorem advance_refs : (advance I b fit C c pad neg vs agree dim s positive).1.refs=
    (storedEdge I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
      (cursor_read_fields s positive) (cursor_step_room s positive)).value.1 :=
  congrArg Cursor.refs (congrArg Prod.fst (advance.eq_1 I b fit C c pad neg vs agree dim s positive))

theorem advance_ptr : (advance I b fit C c pad neg vs agree dim s positive).1.ptr=
    (storedEdge I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
      (cursor_read_fields s positive) (cursor_step_room s positive)).value.2 :=
  congrArg Cursor.ptr (congrArg Prod.fst (advance.eq_1 I b fit C c pad neg vs agree dim s positive))

theorem advance_remaining : (advance I b fit C c pad neg vs agree dim s positive).1.remaining=s.remaining-1 :=
  congrArg Cursor.remaining (congrArg Prod.fst (advance.eq_1 I b fit C c pad neg vs agree dim s positive))

theorem advance_charge : (advance I b fit C c pad neg vs agree dim s positive).2=
    (storedEdge I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
      (cursor_read_fields s positive) (cursor_step_room s positive)).bitOperations+2*(vertexCount (globalWidth I b) vs).bitOperations+12*fee (globalWidth I b) :=
  congrArg Prod.snd (advance.eq_1 I b fit C c pad neg vs agree dim s positive)

theorem advance_extension : Extension s.heap (advance I b fit C c pad neg vs agree dim s positive).1.heap :=
  extension_right_eq _ _ _ (advance_heap I b fit C c pad neg vs agree dim s positive)
    (step_extension I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
      (cursor_read_fields s positive) (cursor_step_room s positive))

theorem advance_next : (advance I b fit C c pad neg vs agree dim s positive).1.heap.next≤s.heap.next+3 := by
  have eq:=congrArg Heap.next (advance_heap I b fit C c pad neg vs agree dim s positive)
  exact Nat.le_trans (Nat.le_of_eq eq) (step_next I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive))

theorem advance_words : (advance I b fit C c pad neg vs agree dim s positive).1.heap.allocatedWords≤
    s.heap.allocatedWords+3*vs.length+12 := by
  have eq:=congrArg Heap.allocatedWords (advance_heap I b fit C c pad neg vs agree dim s positive)
  exact Nat.le_trans (Nat.le_of_eq eq) (step_words I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive))

theorem advance_rep (D : Scatter.Matrices vs.length) (rep : PairRep s.heap s.refs dim D)
    (e : Code) (es : List Code) (codes : CodesRep s.heap (global_large I b) s.ptr (e::es)) :
    PairRep (advance I b fit C c pad neg vs agree dim s positive).1.heap
      (advance I b fit C c pad neg vs agree dim s positive).1.refs dim
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value := by
  have step:=step_representation I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive) D rep
  have eq:=(codes_head s.heap (global_large I b) s.ptr e es codes).1
  have target:=congrArg (fun x => (GraphBit.scatterStep I b C c pad neg vs agree D x).value) eq
  have exactStep:=pair_target_eq _ _ dim _ _ step target
  exact pair_inputs_eq _ _ _ _ dim _
    (advance_heap I b fit C c pad neg vs agree dim s positive)
    (advance_refs I b fit C c pad neg vs agree dim s positive) exactStep

theorem advance_tail (e : Code) (es : List Code)
    (codes : CodesRep s.heap (global_large I b) s.ptr (e::es)) :
    CodesRep (advance I b fit C c pad neg vs agree dim s positive).1.heap (global_large I b)
      (advance I b fit C c pad neg vs agree dim s positive).1.ptr es := by
  have tail:=step_tail_rep I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive) e es codes
  rw [advance_heap I b fit C c pad neg vs agree dim s positive,
    advance_ptr I b fit C c pad neg vs agree dim s positive]
  exact tail

theorem advance_cost : (advance I b fit C c pad neg vs agree dim s positive).2≤
    25000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have step:=stored_step_bound I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive) (cursor_read_member s positive)
  have size:=supplied_vertices_size I vs agree
  have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
  have factor : 6*vs.length+16≤208*(N I+1)^2 := by omega
  have feeBound:=Nat.mul_le_mul factor (global_fee_linear I b)
  have eq : (208*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=3328000000*(N I+1)^2*(combinedWidth I b)^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^2) 16000000 ((combinedWidth I b)^2)]
    omega
  rw [eq] at feeBound
  rw [advance_charge,vertex_count_charge]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at step feeBound ⊢
  omega

end Advance
end Loop
end Ohlc
