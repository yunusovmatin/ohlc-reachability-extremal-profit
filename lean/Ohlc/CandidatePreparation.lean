import Ohlc.CandidateWidths
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

structure StoredPrepared (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) where
  state : Cursor I b (buildCache I).value c
  indexRef : Word (globalWidth I b)
  packet : IndexPacket (globalWidth I b)
  cost : Nat
  dimension : Dimension (globalWidth I b) packet.count.val
  matrices : PairRep state.heap state.refs dimension (Scatter.empty packet.count.val)
  codes : CodesRep state.heap (global_large I b) state.ptr (reference I c)
  count_eq : state.remaining=(reference I c).length
  vertex_count : packet.count.val=(Bridge.vertices I).length
  extended : Extension (executeCanonical I b fit).heap state.heap
  index_eq : indexRef=(executeCanonical I b fit).value.1
  packet_eq : packet=(executeCanonical I b fit).value.2
  index_rep : IndexNode state.heap (global_large I b) indexRef packet
  cache_rep : CacheRep I state.heap (global_large I b) packet.cache (buildCache I).value
  vertices_rep : VerticesRep state.heap (global_large I b) packet.vertices (Bridge.vertices I)
  next_le : state.heap.next≤2000*(N I+1)^3
  words_le : state.heap.allocatedWords≤18000*(N I+1)^3
  next_eq : state.heap.next=(executeCanonical I b fit).heap.next+(reference I c).length+3
  words_eq : state.heap.allocatedWords=(executeCanonical I b fit).heap.allocatedWords+11*(reference I c).length+4*packet.count.val+6
  charge : cost≤400000000000000*(N I+1)^4*(combinedWidth I b)^2

theorem front_room_reference (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (executeCanonical I b fit).heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by
  rw [reference_bits I (buildCache I).value c]
  exact canonical_loop_room I b fit (buildCache I).value c

def assembleStored (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (fe : front=executeCanonical I b fit)
    (header : BitWork (IndexPacket (globalWidth I b)))
    (he : header=getIndices front.heap (global_large I b) front.value.1)
    (prod : ProducedFrom I b c (buildCache I).value front.heap header.value.cache)
    (dim : Dimension (globalWidth I b) header.value.count.val)
    (seed : InitialStage prod.result.heap dim) : StoredPrepared I b fit c := by
  let prior:=canonicalRun I b fit
  have pe : header.value=(executeCanonical I b fit).value.2 := by rw [he,fe]; exact stored_header_reads I b fit
  have ext0:=@extension_trans (globalWidth I b) front.heap prod.result.heap seed.result.heap prod.extended seed.extended
  have ext : Extension (executeCanonical I b fit).heap seed.result.heap :=
    Eq.mp (congrArg (fun H=>Extension H seed.result.heap) (congrArg (fun f=>f.heap) fe)) ext0
  have codeRep:=codes_rep_extension seed.extended (global_large I b) _ _ prod.codes
  have room : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by rw [fe]; exact front_room_reference I b fit c
  have capacity : seed.result.heap.next+3*prod.result.value.2.val<2^(globalWidth I b) := by
    rw [seed.next_eq,prod.next_eq,prod.count_eq]; omega
  let state : Cursor I b (buildCache I).value c:=⟨seed.result.heap,prod.result.value.1,seed.result.value,prod.result.value.2.val,capacity,
    ⟨reference I c,prod.count_eq.symm,codeRep,by intro e mem; rw [←candidates_bits_value,←reference_bits I (buildCache I).value c]; exact mem⟩⟩
  have vs : header.value.count.val=(Bridge.vertices I).length := by rw [pe]; exact prior.count_eq
  have size : header.value.count.val≤32*(N I+1)^2 := Nat.le_trans (Nat.le_of_eq vs) (canonical_size I)
  have count : (reference I c).length≤1401*(N I+1)^3 := by
    rw [reference_bits I (buildCache I).value c]; exact actual_candidate_count I (buildCache I).value c
  have oldN : front.heap.next≤233*(N I+1)^2 := by rw [fe]; exact prior.next_le
  have oldW : front.heap.allocatedWords≤1434*(N I+1)^2 := by rw [fe]; exact prior.words_le
  have up23 : (N I+1)^2≤(N I+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have one3 : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  refine ⟨state,front.value.1,header.value,
    front.bitOperations+header.bitOperations+prod.result.bitOperations+seed.result.bitOperations+64*fee (globalWidth I b),
    dim,seed.matrices,codeRep,prod.count_eq,vs,ext,congrArg (fun f=>f.value.1) fe,pe,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have id : front.value.1=(executeCanonical I b fit).value.1:=congrArg (fun f=>f.value.1) fe
    rw [id,pe]; exact index_node_extension ext (global_large I b) _ _ prior.stored
  · exact cache_rep_extension I seed.extended (global_large I b) _ _ prod.cache_rep
  · rw [pe]; exact vertices_rep_extension ext (global_large I b) _ _ prior.represented
  · change seed.result.heap.next≤_
    rw [seed.next_eq,prod.next_eq]; omega
  · change seed.result.heap.allocatedWords≤_
    rw [seed.words_eq,prod.words_eq]
    have c11:=Nat.mul_le_mul_left 11 count
    have v4:=Nat.mul_le_mul_left 4 size
    omega
  · change seed.result.heap.next=_
    rw [seed.next_eq,prod.next_eq]
    have h : front.heap.next=(executeCanonical I b fit).heap.next:=congrArg (fun f=>f.heap.next) fe
    rw [h]
  · change seed.result.heap.allocatedWords=_
    rw [seed.words_eq,prod.words_eq]
    have h : front.heap.allocatedWords=(executeCanonical I b fit).heap.allocatedWords:=congrArg (fun f=>f.heap.allocatedWords) fe
    rw [h]
  · have fc : front.bitOperations≤4000000000000*(N I+1)^4*(combinedWidth I b)^2 := by rw [fe]; exact prior.charge
    have hd : header.bitOperations=24*fee (globalWidth I b) := by rw [he,get_indices_cost]
    have pc:=prod.charge
    have sc:=seed.charge
    have up24 : (N I+1)^2≤(N I+1)^4:=Nat.pow_le_pow_right (by omega) (by decide)
    have unit4 : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
    have scalar : 20*header.value.count.val+118≤1000*(N I+1)^4 := by omega
    have more:=Nat.mul_le_mul scalar (global_fee_linear I b)
    have norm : (1000*(N I+1)^4)*(16000000*(combinedWidth I b)^2)=16000000000*(N I+1)^4*(combinedWidth I b)^2 := by
      calc
        _=(1000*16000000)*(N I+1)^4*(combinedWidth I b)^2 := by ac_rfl
        _=_ := rfl
    rw [norm] at more
    rw [hd]
    simp only [Nat.add_mul,Nat.mul_assoc] at sc fc pc more ⊢; omega

attribute [irreducible] assembleStored

def fromStoredHeader (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (front : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b)))
    (fe : front=executeCanonical I b fit) (header : BitWork (IndexPacket (globalWidth I b)))
    (he : header=getIndices front.heap (global_large I b) front.value.1) : StoredPrepared I b fit c :=
  let pe : header.value=(executeCanonical I b fit).value.2 := by rw [he,fe]; exact stored_header_reads I b fit
  let cacheRep : CacheRep I front.heap (global_large I b) header.value.cache (buildCache I).value := by
    rw [pe,fe]; exact (canonicalRun I b fit).cache_rep
  let prod:=generateFromStored I b fit c (buildCache I).value front.heap header.value.cache cacheRep
    (by have room : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by rw [fe]; exact front_room_reference I b fit c
        omega)
  let size : header.value.count.val≤32*(N I+1)^2 := by
    rw [pe]
    exact Nat.le_trans (Nat.le_of_eq (canonicalRun I b fit).count_eq) (canonical_size I)
  let dim:=global_dimension I b header.value.count.val size
  let seed:=initialStage prod.result.heap dim (by
    rw [prod.next_eq]
    have room : front.heap.next+4*(reference I c).length+3<2^(globalWidth I b) := by rw [fe]; exact front_room_reference I b fit c
    omega)
  assembleStored I b fit c front fe header he prod dim seed

attribute [irreducible] fromStoredHeader

def prepareStored (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) : StoredPrepared I b fit c :=
  let front:=executeCanonical I b fit
  let header:=getIndices front.heap (global_large I b) front.value.1
  fromStoredHeader I b fit c front rfl header rfl

attribute [irreducible] prepareStored

end CandidateArena
end Ohlc
