import Ohlc.LoopLength

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

structure Cursor (I : Instance) (b : Nat) (C : Cache I) (c : Component) where
  heap : Heap (globalWidth I b)
  ptr : Word (globalWidth I b)
  refs : Matrices (globalWidth I b)
  remaining : Nat
  capacity : heap.next+3*remaining<2^(globalWidth I b)
  certified : ∃es : List Code, es.length=remaining ∧ CodesRep heap (global_large I b) ptr es ∧
    (∀e∈es,e∈(candidatesWork I C c).value)

theorem cursor_read_member {I : Instance} {b : Nat} {C : Cache I} {c : Component}
    (s : Cursor I b C c) (positive : 0<s.remaining) :
    (readCodeNode s.heap (global_large I b) s.ptr).value.1∈(candidatesWork I C c).value := by
  obtain ⟨es,len,rep,all⟩:=s.certified
  cases es with
  | nil => simp only [List.length_nil] at len; omega
  | cons e es =>
    have eq := (codes_head s.heap (global_large I b) s.ptr e es rep).1
    rw [eq]
    exact all e List.mem_cons_self

theorem cursor_read_fields {I : Instance} {b : Nat} {C : Cache I} {c : Component}
    (s : Cursor I b C c) (positive : 0<s.remaining) :
    CodeFields I (readCodeNode s.heap (global_large I b) s.ptr).value.1 :=
  measured_candidate_fields I C c _ (cursor_read_member s positive)

theorem cursor_step_room {I : Instance} {b : Nat} {C : Cache I} {c : Component}
    (s : Cursor I b C c) (positive : 0<s.remaining) : s.heap.next+3<2^(globalWidth I b) := by
  have h:=s.capacity; omega

theorem cursor_count_width {I : Instance} {b : Nat} {C : Cache I} {c : Component}
    (s : Cursor I b C c) : s.remaining<2^(globalWidth I b) := by have h:=s.capacity; omega

section Advance
variable (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
  (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
  (dim : Dimension (globalWidth I b) vs.length)

/-- One stored node is actually read and compiled. Packet emission/consumption
    occurs in storedEdge. The typed list in certified is a proof witness only. -/
def advance (s : Cursor I b C c) (positive : 0<s.remaining) : Cursor I b C c × Nat :=
  let length:=vertexCount (globalWidth I b) vs
  let edge:=storedEdge I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
    (cursor_read_fields s positive) (cursor_step_room s positive)
  let next : Cursor I b C c :=
    ⟨edge.heap,edge.value.2,edge.value.1,s.remaining-1,
      by
        have bound:=step_next I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
          (cursor_read_fields s positive) (cursor_step_room s positive)
        change edge.heap.next≤s.heap.next+3 at bound
        have space:=s.capacity
        change edge.heap.next+3*(s.remaining-1)<2^(globalWidth I b)
        omega,
      by
        obtain ⟨es,len,rep,all⟩:=s.certified
        cases es with
        | nil => simp only [List.length_nil] at len; omega
        | cons e es =>
          refine ⟨es,by simp only [List.length_cons] at len; omega,?_,?_⟩
          · exact step_tail_rep I b fit C c pad neg vs agree s.heap s.refs dim s.ptr
              (cursor_read_fields s positive) (cursor_step_room s positive) e es rep
          · intro x hx; exact all x (List.mem_cons_of_mem e hx)⟩
  (next,edge.bitOperations+2*length.bitOperations+12*fee (globalWidth I b))

end Advance
end Loop
end Ohlc
