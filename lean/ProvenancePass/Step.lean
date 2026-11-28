import ProvenancePass.State
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena ProvenanceB

theorem code_node_exists {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (e : Code) (es : List Code) (codes : CodesRep H large ptr (e::es)) :
    ∃ packet next, NodeRep H ptr large packet next ∧ decodeCode packet=e := by
  cases codes with
  | cons _ next packet _ _ node dec _ => exact ⟨packet,next,node,dec⟩

theorem tick_prefix (I : Instance) (b : Nat) (fit : InputFits I b)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) (c : Component) (pad neg : Bool)
    (s : State I b c) (positive : 0<s.remaining) (e : Code) (es : List Code)
    (codes : CodesRep s.heap (global_large I b) s.ptr (e::es))
    (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep s.heap s.refs dim D) (own : PairRep s.heap s.owners dim P)
    (past : Trail (globalWidth I b)) (owned : Owned I b c pad neg s.heap past D P) :
    let moved := (tick I b fit _ dim c pad neg s).1
    let scores := (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value
    PairRep moved.heap moved.refs dim scores ∧
    Traversed moved.heap (global_large I b) s.ptr moved.ptr [(s.ptr,e)] ∧
    ∃ Q, PairRep moved.heap moved.owners dim Q ∧ Owned I b c pad neg moved.heap (past++[(s.ptr,e)]) scores Q := by
  let ready := state_ready s positive
  let room := state_room s positive
  let t := StoredPreparation.instruction I b fit s.heap s.header s.ptr (Bridge.vertices I).length c pad neg ready
  let out := consume I b fit s.heap s.header s.ptr s.refs s.owners _ dim c pad neg ready room
  have gen : e ∈ CandidateArena.reference I c := by
    obtain ⟨xs,len,rep,all⟩ := s.codes
    have head := (Loop.codes_head s.heap (global_large I b) s.ptr e es codes).1
    cases xs with
    | nil => simp only [List.length_nil] at len; omega
    | cons x xs =>
      have same := (Loop.codes_head s.heap (global_large I b) s.ptr x xs rep).1
      rw [←head,same]
      exact all x List.mem_cons_self
  have fields := measured_candidate_fields I (buildCache I).value c e (by
    rw [←candidates_bits_value,←CandidateArena.reference_bits I (buildCache I).value c]
    exact gen)
  have eq : t = (Arena.compileBits I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields).value :=
    StoredPreparation.instruction_exact I b fit s.heap s.header s.ptr c pad neg ready e es codes fields dim
  have step := compile_bits_scatter_value I b fit (buildCache I).value c pad neg (Bridge.vertices I) rfl e fields D
  rw [←eq] at step
  have desc : Describes I b c pad neg e t := by rw [eq]; exact instruction_describes I b fit c pad neg e fields
  have ext : Extension s.heap out.heap := consume_extension I b fit s.heap s.header s.ptr s.refs s.owners _ dim c pad neg ready room
  have rep : PairRep out.heap out.value.1.1 dim (transferValue D t) ∧
      PairRep out.heap out.value.1.2 dim (ownerValue P s.ptr (preference s.heap s.refs dim t).value t) :=
    attach_rep s.heap (global_large I b) s.refs s.owners dim room s.ptr t D P num own
  have cursor : out.value.2 = (readCodeNode s.heap (global_large I b) s.ptr).value.2 :=
    StoredPreparation.compile_next I b fit s.heap s.header s.ptr c pad neg ready
  obtain ⟨packet,next,node,dec⟩ := code_node_exists s.heap (global_large I b) s.ptr e es codes
  have read := read_node_value s.heap (global_large I b) s.ptr packet next node
  rw [read] at cursor
  have trail : Traversed out.heap (global_large I b) s.ptr out.value.2 [(s.ptr,e)] :=
    .cons (node_rep_extension ext _ _ _ _ node) dec (by rw [cursor]; exact .nil _)
  have preserve := ownership_step I b c pad neg ext past s.ptr e packet next node dec s.refs dim D P num owned t desc
  rw [step] at preserve
  have numbers := rep.1
  rw [step] at numbers
  simp only [tick,dif_pos positive]
  exact ⟨numbers,trail,_,rep.2,preserve⟩

end Ohlc.ProvenancePass
