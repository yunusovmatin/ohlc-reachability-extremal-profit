import StoredPreparation.Assemble

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem execution_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).1.heap.next+3<2^(globalWidth I b) := by
  have size:=execute_next_bound I b fit c pad neg
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

def prepare (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let loop:=execute I b fit c pad neg
  let s:=loop.1
  let rs:=ranks I b fit s.heap s.header s.head (by have h:=execution_room I b fit c pad neg;change s.heap.next+3<_ at h;omega)
  let result:=assemble I b rs.heap s.header s.refs rs.value c pad neg (by
    rw [ranks_next];exact execution_room I b fit c pad neg)
  ⟨result.value,result.heap,loop.2+rs.bitOperations+result.bitOperations+32*fee (globalWidth I b)⟩

theorem finish_stored_index {q : Nat} (p : IndexPacket q) (t : Terminal) :
    finishIndex p t=storedIndex p (terminalSlot t) := by cases t <;> rfl

theorem execute_index (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    IndexNode (execute I b fit c pad neg).1.heap (global_large I b) (execute I b fit c pad neg).1.header
      (CandidateArena.prepareStored I b fit c).packet := by
  rw [execute_header]
  exact Integration.index_node_extension (execute_extension I b fit c pad neg) (global_large I b)
    _ _ (CandidateArena.prepareStored I b fit c).index_rep

theorem prepare_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    RepresentsQuery I b c pad neg (prepare I b fit c pad neg).heap (prepare I b fit c pad neg).value
      (queryPreparation I (buildCache I).value c pad neg).value := by
  let s:=(execute I b fit c pad neg).1
  let room : s.heap.next+2<2^(globalWidth I b):=by have h:=execution_room I b fit c pad neg;change s.heap.next+3<_ at h;omega
  let rs:=ranks I b fit s.heap s.header s.head room
  have ext:=ranks_extension I b fit s.heap s.header s.head room
  have ready:=header_extension I b ext s.header s.head
  have idx:=Integration.index_node_extension ext (global_large I b) s.header
    (CandidateArena.prepareStored I b fit c).packet (execute_index I b fit c pad neg)
  have idxEq:=get_indices_value rs.heap (global_large I b) s.header (CandidateArena.prepareStored I b fit c).packet idx
  have sem:=(execute_semantics I b fit c pad neg (global_dimension I b (Bridge.vertices I).length (canonical_size I))).1
  rw [scatter_preparation_value] at sem
  have matrices:=Preparation1A.pack_matrix_pair s.heap rs.heap ext s.refs
    (global_dimension I b (Bridge.vertices I).length (canonical_size I)) _ sem
  have labs:=ranks_rep I b fit s.heap s.header s.head room
  have start : (getIndices rs.heap (global_large I b) s.header).value.start.val=
      (lookupWork (Bridge.vertices I) sourceVertex (sourceMem I)).value.val := by
    rw [idxEq,lookup_work_value]
    exact CandidateArena.prepared_indices_exact I b fit c 0
  have finish : (finishIndex (getIndices rs.heap (global_large I b) s.header).value c.terminal).val=
      (lookupWork (Bridge.vertices I) (.terminal c.terminal) (terminalMem I c.terminal)).value.val := by
    rw [idxEq,finish_stored_index,lookup_work_value]
    simpa only [wanted_terminal] using CandidateArena.prepared_indices_exact I b fit c (terminalSlot c.terminal)
  have result:=assemble_rep I b rs.heap s.header s.refs rs.value c pad neg
    (by dsimp only [rs];rw [ranks_next];exact execution_room I b fit c pad neg) ready matrices labs start finish
  exact result

end StoredPreparation
end Ohlc
