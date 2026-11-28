import Ohlc.IntegrationBounds
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

structure ConnectedRun (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) where
  result : SharedResult I b C c
  indexRef : Word (globalWidth I b)
  packet : IndexPacket (globalWidth I b)
  cost : Nat
  index_eq : indexRef=(executeCanonical I b fit).value.1
  packet_eq : packet=(executeCanonical I b fit).value.2
  matrices : PairRep result.state.heap result.state.refs
    (global_dimension I b vs.length (supplied_vertices_size I vs agree))
    (GraphBit.scatterPreparation I b C c pad neg vs agree).value
  codes : CodesRep result.state.heap (global_large I b) result.firstCode (candidatesBits I C c).value
  empty : result.state.ptr=zeroWord (globalWidth I b) ∧ result.state.remaining=0
  extended : Extension (executeCanonical I b fit).heap result.state.heap
  index_rep : IndexNode result.state.heap (global_large I b) indexRef packet
  cache_rep : CacheRep I result.state.heap (global_large I b) packet.cache C
  vertices_rep : VerticesRep result.state.heap (global_large I b) packet.vertices vs
  filtered_rep : VerticesRep result.state.heap (global_large I b) packet.filtered (filteredList I)
  indices_exact : ∀j : Fin 4,(storedIndex packet j).val=(Bridge.locate (Bridge.vertices I) (wanted j) (wanted_mem I j)).val
  next_le : result.state.heap.next≤6000*(N I+1)^3
  capacity : result.state.heap.next<2^(globalWidth I b)
  words_le : result.state.heap.allocatedWords≤170000*(N I+1)^5
  charge : cost≤50000000000000*(N I+1)^5*(combinedWidth I b)^2

def assembleConnected (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (front_eq : front=executeCanonical I b fit)
    (header : BitWork (IndexPacket (globalWidth I b)))
    (header_eq : header=getIndices front.heap (global_large I b) front.value.1)
    (run : SharedRun I b C c pad neg vs agree (global_dimension I b vs.length (supplied_vertices_size I vs agree)) front.heap) :
    ConnectedRun I b fit C c pad neg vs agree := by
  let prior:=canonicalRun I b fit
  have packetEq : header.value=(executeCanonical I b fit).value.2 := by
    rw [header_eq,front_eq]; exact stored_header_reads I b fit
  have ext : Extension (executeCanonical I b fit).heap run.result.state.heap :=
    Eq.mp (congrArg (fun J=>Extension J run.result.state.heap) (congrArg (fun a=>a.heap) front_eq)) run.extended
  have oldN : front.heap.next≤233*(N I+1)^2 := by rw [front_eq]; exact prior.next_le
  have oldW : front.heap.allocatedWords≤1434*(N I+1)^2 := by rw [front_eq]; exact prior.words_le
  have n:=shared_segment_polynomial I b C c front.heap oldN _ run.next_le
  have w:=shared_words_polynomial I C c vs agree front.heap.allocatedWords run.result.state.heap.allocatedWords oldW run.words_le
  refine ⟨run.result,front.value.1,header.value,front.bitOperations+header.bitOperations+run.result.cost+48*fee (globalWidth I b),
    congrArg (fun a=>a.value.1) front_eq,packetEq,run.matrices,run.codes,run.empty,ext,?_,?_,?_,?_,?_,n,?_,w,?_⟩
  · have idEq : front.value.1=(executeCanonical I b fit).value.1 :=congrArg (fun a=>a.value.1) front_eq
    rw [idEq,packetEq]
    exact index_node_extension ext (global_large I b) _ _ prior.stored
  · rw [packetEq]
    have cr:=cache_rep_extension I ext (global_large I b) _ _ prior.cache_rep
    have ce : (buildCache I).value=C := cache_value_unique I _ _
    exact Eq.mp (congrArg (fun D=>CacheRep I run.result.state.heap (global_large I b) (executeCanonical I b fit).value.2.cache D) ce) cr
  · rw [packetEq]
    have vr:=vertices_rep_extension ext (global_large I b) _ _ prior.represented
    exact Eq.mpr (congrArg (fun xs=>VerticesRep run.result.state.heap (global_large I b) (executeCanonical I b fit).value.2.vertices xs) agree) vr
  · rw [packetEq]; exact vertices_rep_extension ext (global_large I b) _ _ prior.filtered_rep
  · intro j; rw [packetEq]; exact canonical_index_exact I b fit j
  · have cap:=global_cubic_capacity I b; omega
  · have ca : front.bitOperations≤4000000000000*(N I+1)^4*(combinedWidth I b)^2 := by rw [front_eq]; exact prior.charge
    have hd : header.bitOperations=24*fee (globalWidth I b) := by rw [header_eq,get_indices_cost]
    have loop:=shared_bit_bound I b fit C c pad neg vs agree _ front.heap run
    have up:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 4000000000000
      (Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 4≤5 by decide)))
    have one : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
    have of:=Nat.mul_le_mul_right ((combinedWidth I b)^2) one
    have feeBound:=global_fee_linear I b
    rw [hd]
    simp only [Nat.mul_assoc] at ca loop up of feeBound ⊢; omega

attribute [irreducible] assembleConnected

/-- Actual canonical frontend once, charged stored-header read, then append and
    consume in its heap. C/vs remain supplied typed runtime interfaces. -/
def executeConnected (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    ConnectedRun I b fit C c pad neg vs agree :=
  let front:=executeCanonical I b fit
  let header:=getIndices front.heap (global_large I b) front.value.1
  let dim:=global_dimension I b vs.length (supplied_vertices_size I vs agree)
  let run:=executeFrom I b fit C c pad neg vs agree dim front.heap (canonical_loop_room I b fit C c)
  assembleConnected I b fit C c pad neg vs agree front rfl header rfl run

attribute [irreducible] executeConnected

end Integration
end Ohlc
