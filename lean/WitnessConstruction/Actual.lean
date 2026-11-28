import WitnessConstruction.Interpret
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration
attribute [local irreducible] ProvenancePass.complete Bridge.vertices StoredPreparation.ranks pack

theorem rank_room {q n : Nat} {H : Heap q} (h : H.next+2*n+4<2^q) :
    H.next+2<2^q := by omega

theorem result_size (I : Instance) (b : Nat) (c : Component) (r : ProvenancePass.Result I b c) :
    r.size≤32*(N I+1)^2 := by rw [r.canonical]; exact canonical_size I

theorem boundary_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    r.state.heap.next+2*r.size+4<2^(globalWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  have h : r.state.heap.next≤9008*(N I+1)^3 :=
    (ProvenancePass.full_provenance_root I b fit c pad neg).2.2.2.2.2.2.1
  have s := result_size I b c r
  have a : 0<N I+1 := by omega
  have two := Nat.pow_le_pow_right a (show 2≤3 by decide)
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ a
  have cap := global_cubic_capacity I b
  change r.state.heap.next+2*r.size+4<_
  omega

def storedRanks (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  StoredPreparation.ranks I b fit r.state.heap r.state.header r.state.head (rank_room room)

def storedPack (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b))
    (p : IndexPacket (globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let rs := storedRanks I b fit c r room
  pack rs.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension p
    r.state.refs r.state.owners rs.value c pad neg (by
      dsimp only [rs,storedRanks]
      rw [StoredPreparation.ranks_next]
      omega)

def fromResult (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b)) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let h := getIndices r.state.heap (global_large I b) r.state.header
  let rs := storedRanks I b fit c r room
  let o := pack rs.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension h.value
    r.state.refs r.state.owners rs.value c pad neg (by
      dsimp only [rs,storedRanks]
      rw [StoredPreparation.ranks_next]
      omega)
  ⟨o.value,o.heap,h.bitOperations+rs.bitOperations+o.bitOperations+12*fee (globalWidth I b)⟩

theorem from_result_formula (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b)) :
    let h := getIndices r.state.heap (global_large I b) r.state.header
    let out := storedPack I b fit c pad neg r room h.value
    fromResult I b fit c pad neg r room=
      ⟨out.value,out.heap,h.bitOperations+(storedRanks I b fit c r room).bitOperations+
        out.bitOperations+12*fee (globalWidth I b)⟩ := rfl

theorem from_result_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b)) :
    let h := (getIndices r.state.heap (global_large I b) r.state.header).value
    let out := fromResult I b fit c pad neg r room
    out.heap=(storedPack I b fit c pad neg r room h).heap ∧
    out.value=(storedPack I b fit c pad neg r room h).value := ⟨rfl,rfl⟩

def execute (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let r := ProvenancePass.complete I b fit c pad neg
  let out := fromResult I b fit c pad neg r (boundary_room I b fit c pad neg)
  ⟨out.value,out.heap,r.bitOperations+out.bitOperations+12*fee (globalWidth I b)⟩

theorem execute_heap (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    (execute I b fit c pad neg).heap=
      (fromResult I b fit c pad neg r (boundary_room I b fit c pad neg)).heap := rfl

theorem execute_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    (execute I b fit c pad neg).value=
      (fromResult I b fit c pad neg r (boundary_room I b fit c pad neg)).value := rfl

theorem boundary_live (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let out := execute I b fit c pad neg
    out.value.val<out.heap.next := by
  let r := ProvenancePass.complete I b fit c pad neg
  let room := boundary_room I b fit c pad neg
  let rs := storedRanks I b fit c r room
  let p := (getIndices r.state.heap (global_large I b) r.state.header).value
  have next : rs.heap.next=r.state.heap.next+2 :=
    StoredPreparation.ranks_next I b fit r.state.heap r.state.header r.state.head (rank_room room)
  have room' : rs.heap.next+2*r.size+2<2^(globalWidth I b) := by
    have h : r.state.heap.next+2*r.size+4<2^(globalWidth I b) := room
    omega
  dsimp only
  rw [execute_heap,execute_value]
  obtain ⟨h,v⟩ := from_result_value I b fit c pad neg r room
  rw [h,v]
  exact pack_live rs.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension p
    r.state.refs r.state.owners rs.value c pad neg room'

theorem actual_frame (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b)) :
    let H := r.state.heap
    let q := globalWidth I b
    let n := r.size
    let out := fromResult I b fit c pad neg r room
    Extension H out.heap ∧ out.heap.next=H.next+2*n+4 ∧
    out.heap.allocatedWords=H.allocatedWords+2*n+4+n*(2*n+6)+n+16 ∧
    out.bitOperations≤600000000000*(N I+1)^4*(combinedWidth I b)^2+(28*n*n+46*n+143)*fee q := by
  let q := globalWidth I b
  let s := r.state
  let rs := storedRanks I b fit c r room
  let p := getIndices s.heap (global_large I b) s.header
  have nxt : rs.heap.next=s.heap.next+2 := StoredPreparation.ranks_next I b fit s.heap s.header s.head (rank_room room)
  have ext : Extension s.heap rs.heap := StoredPreparation.ranks_extension I b fit s.heap s.header s.head (rank_room room)
  have words := StoredPreparation.ranks_words I b fit s.heap s.header s.head (rank_room room)
  change rs.heap.allocatedWords=s.heap.allocatedWords+2*(Bridge.vertices I).length+4 at words
  rw [←r.canonical] at words
  have rc := StoredPreparation.ranks_cost I b fit s.heap s.header s.head (rank_room room)
  change rs.bitOperations≤_ at rc
  have hc := get_indices_cost s.heap (global_large I b) s.header
  change p.bitOperations=24*fee q at hc
  let out := storedPack I b fit c pad neg r room p.value
  have packedRoom : rs.heap.next+2*r.size+2<2^q := by
    change s.heap.next+2*r.size+4<2^q at room
    omega
  have f := pack_frame rs.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension
    p.value s.refs s.owners rs.value c pad neg packedRoom
  have ext2 : Extension rs.heap out.heap := f.1
  have next2 : out.heap.next=rs.heap.next+2*r.size+2 := f.2.1
  have words2 : out.heap.allocatedWords=rs.heap.allocatedWords+r.size*(2*r.size+6)+r.size+16 := f.2.2.1
  have charge : out.bitOperations≤(28*r.size*r.size+46*r.size+107)*fee q := f.2.2.2
  have goalExt : Extension s.heap out.heap := extension_trans ext ext2
  have goalNext : out.heap.next=s.heap.next+2*r.size+4 := by rw [next2,nxt]; omega
  have goalWords : out.heap.allocatedWords=s.heap.allocatedWords+2*r.size+4+r.size*(2*r.size+6)+r.size+16 := by rw [words2,words]
  dsimp only
  rw [from_result_formula]
  exact ⟨goalExt,goalNext,goalWords,by
    change p.bitOperations+rs.bitOperations+out.bitOperations+12*fee q≤_
    dsimp only [q] at charge hc ⊢
    simp only [Nat.add_mul] at charge ⊢
    omega⟩
 
end Ohlc.WitnessConstruction

