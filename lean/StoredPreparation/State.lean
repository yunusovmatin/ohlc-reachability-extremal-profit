import StoredPreparation.Gate1

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

structure State (I : Instance) (b : Nat) (c : Component) where
  heap : Heap (globalWidth I b)
  header : Word (globalWidth I b)
  ptr : Word (globalWidth I b)
  refs : Storage.Matrices (globalWidth I b)
  remaining : Nat
  capacity : heap.next+3*remaining<2^(globalWidth I b)
  head : HeaderReady I b heap header
  codes : ∃es,es.length=remaining ∧ CodesRep heap (global_large I b) ptr es ∧
    ∀e∈es,e∈CandidateArena.reference I c

theorem state_ready {I : Instance} {b : Nat} {c : Component}
    (s : State I b c) (positive : 0<s.remaining) : Ready I b s.heap s.header s.ptr c := by
  refine ⟨s.head,?_⟩
  obtain ⟨es,len,rep,all⟩:=s.codes
  cases es with
  | nil=>simp only [List.length_nil] at len;omega
  | cons e es=>exact ⟨e,es,rep,all e List.mem_cons_self⟩

theorem state_room {I : Instance} {b : Nat} {c : Component}
    (s : State I b c) (positive : 0<s.remaining) : s.heap.next+3<2^(globalWidth I b) := by
  have room:=s.capacity;omega

/-- New consumer in the actual persistent loop; the certified code list is
    erased. Only stored pointers, references and bounded counts are carried. -/
def tick (I : Instance) (b : Nat) (fit : InputFits I b) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (s : State I b c) : State I b c × Nat :=
  if positive : 0<s.remaining then
    let ready:=state_ready s positive
    let room:=state_room s positive
    let moved:=consume I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room
    let next : State I b c:=⟨moved.heap,s.header,moved.value.2,moved.value.1,s.remaining-1,
      by
        have bound:=consume_next_bound I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room
        change moved.heap.next≤s.heap.next+3 at bound
        have old:=s.capacity
        change moved.heap.next+3*(s.remaining-1)<2^(globalWidth I b)
        omega,
      consume_header I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room,
      by
        obtain ⟨es,len,rep,all⟩:=s.codes
        cases es with
        | nil=>simp only [List.length_nil] at len;omega
        | cons e es=>
          exact ⟨es,by simp only [List.length_cons] at len;omega,
            consume_tail I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room e es rep,
            fun x hx=>all x (List.mem_cons_of_mem e hx)⟩⟩
    (next,moved.bitOperations+16*fee (globalWidth I b))
  else (s,4*fee (globalWidth I b))

section Tick
variable (I : Instance) (b : Nat) (fit : InputFits I b) (n : Nat) (dim : Dimension (globalWidth I b) n)
  (c : Component) (pad neg : Bool) (s : State I b c) (positive : 0<s.remaining)
include positive

theorem tick_remaining : (tick I b fit n dim c pad neg s).1.remaining=s.remaining-1 := by
  simp only [tick,dif_pos positive]

theorem tick_header : (tick I b fit n dim c pad neg s).1.header=s.header := by
  simp only [tick,dif_pos positive]

theorem tick_extension : Extension s.heap (tick I b fit n dim c pad neg s).1.heap := by
  simp only [tick,dif_pos positive]
  exact consume_extension I b fit s.heap s.header s.ptr s.refs n dim c pad neg
    (state_ready s positive) (state_room s positive)

theorem tick_next : (tick I b fit n dim c pad neg s).1.heap.next≤s.heap.next+3 := by
  simp only [tick,dif_pos positive]
  exact consume_next_bound I b fit s.heap s.header s.ptr s.refs n dim c pad neg
    (state_ready s positive) (state_room s positive)

theorem tick_words : (tick I b fit n dim c pad neg s).1.heap.allocatedWords≤s.heap.allocatedWords+3*n+12 := by
  simp only [tick,dif_pos positive]
  exact consume_words I b fit s.heap s.header s.ptr s.refs n dim c pad neg
    (state_ready s positive) (state_room s positive)

theorem tick_cost (size : n≤32*(N I+1)^2) :
    (tick I b fit n dim c pad neg s).2≤34000000000000*(N I+1)^2*(combinedWidth I b)^2+16*fee (globalWidth I b) := by
  simp only [tick,dif_pos positive]
  exact Nat.add_le_add_right (consume_cost I b fit s.heap s.header s.ptr s.refs n dim size c pad neg
    (state_ready s positive) (state_room s positive)) _

theorem tick_tail (e : Code) (es : List Code) (rep : CodesRep s.heap (global_large I b) s.ptr (e::es)) :
    CodesRep (tick I b fit n dim c pad neg s).1.heap (global_large I b) (tick I b fit n dim c pad neg s).1.ptr es := by
  simp only [tick,dif_pos positive]
  exact consume_tail I b fit s.heap s.header s.ptr s.refs n dim c pad neg
    (state_ready s positive) (state_room s positive) e es rep

end Tick

theorem tick_matrix (I : Instance) (b : Nat) (fit : InputFits I b)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) (c : Component) (pad neg : Bool)
    (s : State I b c) (positive : 0<s.remaining) (e : Code) (es : List Code)
    (codes : CodesRep s.heap (global_large I b) s.ptr (e::es))
    (D : Scatter.Matrices (Bridge.vertices I).length) (matrices : PairRep s.heap s.refs dim D) :
    PairRep (tick I b fit (Bridge.vertices I).length dim c pad neg s).1.heap
      (tick I b fit (Bridge.vertices I).length dim c pad neg s).1.refs dim
      (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value := by
  have generated : e∈CandidateArena.reference I c := by
    obtain ⟨xs,len,rep,all⟩:=s.codes
    have head:=(Loop.codes_head s.heap (global_large I b) s.ptr e es codes).1
    cases xs with
    | nil=>simp only [List.length_nil] at len;omega
    | cons x xs=>
      have same:=(Loop.codes_head s.heap (global_large I b) s.ptr x xs rep).1
      rw [←head,same];exact all x List.mem_cons_self
  have fields:=measured_candidate_fields I (buildCache I).value c e (by
    rw [←candidates_bits_value,←CandidateArena.reference_bits I (buildCache I).value c];exact generated)
  simp only [tick,dif_pos positive]
  exact consume_matrix I b fit s.heap s.header s.ptr s.refs c pad neg (state_ready s positive)
    (state_room s positive) e es codes fields dim D matrices

end StoredPreparation
end Ohlc
