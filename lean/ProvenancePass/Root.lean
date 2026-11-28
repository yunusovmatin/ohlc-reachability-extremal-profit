import ProvenancePass.Readout
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

structure Result (I : Instance) (b : Nat) (c : Component) where
  size : Nat
  dimension : Dimension (globalWidth I b) size
  canonical : size=(Bridge.vertices I).length
  state : State I b c
  tables : Scatter.Matrices size × Scatter.Matrices size
  bitOperations : Nat

/-- One stored preparation and one cursor loop, followed by charged matrix reads. -/
def complete (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) : Result I b c :=
  let p := CandidateArena.prepareStored I b fit c
  let s := seed I b fit c p
  let out := run I b fit p.packet.count.val p.dimension c pad neg s.1.remaining s.1 s.2
  let view := readTables out.1.heap out.1.refs out.1.owners p.dimension
  ⟨p.packet.count.val,p.dimension,p.vertex_count,out.1,view.value,
    out.2+view.bitOperations+24*fee (globalWidth I b)⟩

theorem complete_state (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (complete I b fit c pad neg).state=(produce I b fit c pad neg).1 := rfl

def leaf (I : Instance) (b : Nat) (c : Component) (result : Result I b c) (one : Bool)
    (i j : Bridge.Index I) : BitWork (Option (Word (globalWidth I b) × Code × Int)) :=
  readLeaf result.state.heap (global_large I b) result.state.refs result.state.owners result.dimension one
    (Fin.cast result.canonical.symm i) (Fin.cast result.canonical.symm j)

theorem leaf_correct (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (result : Result I b c) (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep result.state.heap result.state.refs (global_dimension I b _ (CanonicalArena.canonical_size I)) D)
    (own : PairRep result.state.heap result.state.owners (global_dimension I b _ (CanonicalArena.canonical_size I)) P)
    (trail : Trail (globalWidth I b)) (valid : Owned I b c pad neg result.state.heap trail D P)
    (one : Bool) (i j : Bridge.Index I) :
    match cell D one i j with
    | .infinity => (leaf I b c result one i j).value = none
    | .finite gain => ∃ p e, (leaf I b c result one i j).value = some (p,e,gain) ∧
      p.val<result.state.heap.next ∧ (p,e)∈trail ∧ Bridge.Legal I c pad e ∧
      source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
      resource e=units one ∧ Bridge.sign neg (weight I e)=gain := by
  cases result with
  | mk size dim canonical s tables cost =>
    subst size
    exact read_leaf_correct I b c pad neg s.heap s.refs s.owners dim D P num own trail valid one i j

theorem materialised_cells (I : Instance) (b : Nat) {n : Nat} (eq : n=(Bridge.vertices I).length)
    (H : Heap (globalWidth I b)) (refs owners : Storage.Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) n) (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep H refs (global_dimension I b _ (CanonicalArena.canonical_size I)) D)
    (own : PairRep H owners (global_dimension I b _ (CanonicalArena.canonical_size I)) P)
    (one : Bool) (i j : Bridge.Index I) :
    let view := (readTables H refs owners dim).value
    cell view.1 one (Fin.cast eq.symm i) (Fin.cast eq.symm j)=cell D one i j ∧
    cell view.2 one (Fin.cast eq.symm i) (Fin.cast eq.symm j)=cell P one i j := by
  subst n
  rw [read_tables_rep H refs owners dim D P num own]
  exact ⟨rfl,rfl⟩

theorem score_adjacency (I : Instance) (b : Nat) (c : Component) (pad neg one : Bool) (i j : Bridge.Index I) :
    cell (scores I b c pad neg) one i j=Bridge.adjacency I c pad neg (units one) i j := by
  cases one
  · exact GraphBit.scatter_preparation_adjacency I b (buildCache I).value c pad neg 0 i j
  · exact GraphBit.scatter_preparation_adjacency I b (buildCache I).value c pad neg 1 i j

theorem full_lookup_budget (I : Instance) (b : Nat) {n : Nat} (size : n≤32*(N I+1)^2) :
    2*n*n*(48*fee (globalWidth I b))≤1600000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  let A := N I+1
  let L := combinedWidth I b
  change n≤32*A^2 at size
  have prod := Nat.mul_le_mul size size
  have norm : (32*A^2)*(32*A^2)=1024*A^4 := by
    calc
      _=(32*32)*(A^2*A^2):=by ac_rfl
      _=_:=by rw [←Nat.pow_add]
  rw [norm] at prod
  have scaled := Nat.mul_le_mul prod (Nat.mul_le_mul_left 96 (global_fee_linear I b))
  have lhs : n*n*(96*fee (globalWidth I b))=2*n*n*(48*fee (globalWidth I b)) := by
    calc
      _=n*n*((2*48)*fee (globalWidth I b)):=rfl
      _=_:=by ac_rfl
  have rhs : (1024*A^4)*(96*(16000000*L^2))=1572864000000*A^4*L^2 := by
    calc
      _=(1024*96*16000000)*A^4*L^2:=by ac_rfl
      _=_:=rfl
  rw [lhs,rhs] at scaled
  change _≤1600000000000*A^4*L^2
  exact Nat.le_trans scaled (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

theorem complete_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := complete I b fit c pad neg
    r.bitOperations+2*r.size*r.size*(48*fee (globalWidth I b))≤51000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let p := CandidateArena.prepareStored I b fit c
  let out := produce I b fit c pad neg
  let A := N I+1
  let L := combinedWidth I b
  have size : p.packet.count.val≤32*A^2 := by rw [p.vertex_count]; exact CanonicalArena.canonical_size I
  have scan := full_lookup_budget I b size
  have read := read_tables_cost I b out.1.heap out.1.refs out.1.owners p.dimension size
  have pass := produce_cost I b fit c pad neg
  change out.2≤_ at pass
  have a : 0<A := by dsimp [A]; omega
  have read5 := Nat.mul_le_mul_right (L^2) (raise_degree a 524000000000 4 5 (by decide))
  have scan5 := Nat.mul_le_mul_right (L^2) (raise_degree a 1600000000000 4 5 (by decide))
  have fee24 := Nat.mul_le_mul_left 24 (global_fee_linear I b)
  have one : 1≤A^5 := Nat.one_le_pow _ _ a
  have fee5 := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 384000000 one)
  change out.2+(readTables out.1.heap out.1.refs out.1.owners p.dimension).bitOperations+24*fee _+
    2*p.packet.count.val*p.packet.count.val*(48*fee _)≤51000000000000000*A^5*L^2
  dsimp only [A,L] at *
  simp only [Nat.mul_assoc,Nat.mul_one] at *
  omega

theorem accounting_fits (I : Instance) (b : Nat) :
    51000000000000000*(N I+1)^5*(combinedWidth I b)^2 < 2^(globalWidth I b) := by
  let L := combinedWidth I b
  have size := Nat.pow_le_pow_left (count_power_bound I) 5
  rw [←Nat.pow_mul] at size
  have width := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=L))) 2
  rw [←Nat.pow_mul] at width
  have scale := Nat.mul_le_mul
    (Nat.mul_le_mul (show 51000000000000000≤2^56 by decide) size) width
  rw [←Nat.pow_add,←Nat.pow_add] at scale
  have exp : 56+countLog I*5+L*2<globalWidth I b := by
    dsimp only [L,globalWidth,combinedWidth]
    omega
  exact Nat.lt_of_le_of_lt scale (Nat.pow_lt_pow_right (by decide : 1<2) exp)

theorem full_provenance_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := CandidateArena.prepareStored I b fit c
    let r := complete I b fit c pad neg
    let s := r.state
    let dim := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
    let D := scores I b c pad neg
    PairRep s.heap s.refs dim D ∧
    s.ptr=zeroWord _ ∧ s.remaining=0 ∧ s.header=p.indexRef ∧
    Extension p.state.heap s.heap ∧ StoredPreparation.HeaderReady I b s.heap s.header ∧
    s.heap.next≤9008*(N I+1)^3 ∧ s.heap.next<2^(globalWidth I b) ∧
    s.heap.allocatedWords≤310000*(N I+1)^5 ∧ s.heap.allocatedWords<2^(globalWidth I b) ∧
    r.bitOperations<2^(globalWidth I b) ∧
    r.bitOperations+2*r.size*r.size*(48*fee (globalWidth I b))≤51000000000000000*(N I+1)^5*(combinedWidth I b)^2 ∧
    ∃ trail P, Traversed s.heap (global_large I b) p.state.ptr s.ptr trail ∧
      trail.map Prod.snd=CandidateArena.reference I c ∧
      PairRep s.heap s.owners dim P ∧ Owned I b c pad neg s.heap trail D P ∧
      (∀ one i j,
        cell r.tables.1 one (Fin.cast r.canonical.symm i) (Fin.cast r.canonical.symm j)=
          Bridge.adjacency I c pad neg (units one) i j ∧
        cell r.tables.2 one (Fin.cast r.canonical.symm i) (Fin.cast r.canonical.symm j)=cell P one i j) ∧
      (∀ one i j,
        (leaf I b c r one i j).bitOperations≤48*fee (globalWidth I b) ∧
        match Bridge.adjacency I c pad neg (units one) i j with
        | .infinity => (leaf I b c r one i j).value=none
        | .finite gain => ∃ ptr e, (leaf I b c r one i j).value=some (ptr,e,gain) ∧
          ptr.val<s.heap.next ∧ (ptr,e)∈trail ∧ Bridge.Legal I c pad e ∧
          source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
          resource e=units one ∧ Bridge.sign neg (weight I e)=gain) := by
  let p := CandidateArena.prepareStored I b fit c
  let r := complete I b fit c pad neg
  let dim := global_dimension I b (Bridge.vertices I).length (CanonicalArena.canonical_size I)
  obtain ⟨num,done,remaining,ext,header,trail,P,walk,order,own,valid⟩ := produce_semantics I b fit c pad neg dim
  obtain ⟨segments,words⟩ := produce_allocation I b fit c pad neg
  have address : r.state.heap.next<2^(globalWidth I b) :=
    Nat.lt_of_le_of_lt (Nat.le_add_right _ _) r.state.capacity
  have wordsFit := Nat.lt_of_le_of_lt words (allocated_words_fit I b)
  have cost := complete_cost I b fit c pad neg
  change r.bitOperations+_≤_ at cost
  have costFit := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right r.bitOperations _) cost) (accounting_fits I b)
  refine ⟨num,done,remaining,header,ext,r.state.head,segments,address,words,wordsFit,costFit,
    cost,trail,P,walk,order,own,valid,?_,?_⟩
  · intro one i j
    have view := materialised_cells I b p.vertex_count r.state.heap r.state.refs r.state.owners
      p.dimension (scores I b c pad neg) P num own one i j
    rw [score_adjacency] at view
    exact view
  · intro one i j
    refine ⟨read_leaf_cost _ _ _ _ _ _ _ _,?_⟩
    rw [←score_adjacency I b c pad neg one i j]
    exact leaf_correct I b c pad neg r (scores I b c pad neg) P num own trail valid one i j

end Ohlc.ProvenancePass
