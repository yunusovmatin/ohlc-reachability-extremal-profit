import ProvenancePass.Run
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem seed_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c)
    (count : p.state.remaining ≤ 1401*(N I+1)^3) :
    p.state.heap.next+3+5*p.state.remaining<2^(globalWidth I b) := by
  have front := p.next_le
  have cap := global_cubic_capacity I b
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem count_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c) :
    p.state.remaining ≤ 1401*(N I+1)^3 := by
  rw [p.count_eq,CandidateArena.reference_bits I (buildCache I).value c]
  exact actual_candidate_count I (buildCache I).value c

def initialiseOwners (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c) : Action (globalWidth I b) (Storage.Matrices (globalWidth I b)) :=
  Storage.initialise p.state.heap p.dimension (by have h := seed_room I b fit c p (count_bound I b fit c p); omega)

def seed (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c) : State I b c × Nat :=
  let owners := initialiseOwners I b fit c p
  let ext := initialise_extension p.state.heap p.dimension (by have h := seed_room I b fit c p (count_bound I b fit c p); omega)
  ⟨⟨owners.heap,p.indexRef,p.state.ptr,p.state.refs,owners.value,p.state.remaining,
     by
       change (Storage.initialise p.state.heap p.dimension _).heap.next+5*p.state.remaining<_
       rw [initialise_next]
       exact seed_room I b fit c p (count_bound I b fit c p),
     StoredPreparation.header_extension I b ext p.indexRef
       ⟨p.packet,p.index_rep,p.vertex_count,p.cache_rep,p.vertices_rep⟩,
     ⟨CandidateArena.reference I c,p.count_eq.symm,
       codes_rep_extension ext (global_large I b) p.state.ptr _ p.codes,fun _ h=>h⟩⟩,
   p.cost+owners.bitOperations+32*fee (globalWidth I b)⟩

def produce (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    State I b c × Nat :=
  let p := CandidateArena.prepareStored I b fit c
  let start := seed I b fit c p
  run I b fit p.packet.count.val p.dimension c pad neg start.1.remaining start.1 start.2

theorem run_dimension_congr (I : Instance) (b : Nat) (fit : InputFits I b)
    (n m : Nat) (eq : n=m) (dn : Dimension (globalWidth I b) n) (dm : Dimension (globalWidth I b) m)
    (c : Component) (pad neg : Bool) (k : Nat) (s : State I b c) (cost : Nat) :
    run I b fit n dn c pad neg k s cost=run I b fit m dm c pad neg k s cost := by
  subst m
  rfl

theorem produce_formula (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    produce I b fit c pad neg =
      let p := CandidateArena.prepareStored I b fit c
      let start := seed I b fit c p
      run I b fit (Bridge.vertices I).length dim c pad neg start.1.remaining start.1 start.2 :=
  run_dimension_congr I b fit _ _ (CandidateArena.prepareStored I b fit c).vertex_count
    (CandidateArena.prepareStored I b fit c).dimension dim c pad neg _ _ _

theorem seed_rep (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    let s := (seed I b fit c p).1
    PairRep s.heap s.refs dim (Scatter.empty _) ∧ PairRep s.heap s.owners dim (Scatter.empty _) ∧
    CodesRep s.heap (global_large I b) s.ptr (CandidateArena.reference I c) ∧
    Extension p.state.heap s.heap := by
  let a := initialiseOwners I b fit c p
  have ext : Extension p.state.heap a.heap := initialise_extension _ _ _
  have num : PairRep a.heap p.state.refs p.dimension (Scatter.empty p.packet.count.val) :=
    ⟨matrix_rep_extension ext _ _ _ p.matrices.zero,matrix_rep_extension ext _ _ _ p.matrices.one⟩
  have own : PairRep a.heap a.value p.dimension (Scatter.empty p.packet.count.val) := initialise_rep _ _ _
  exact ⟨StoredPreparation.empty_pair_dimension p.vertex_count _ _ _ dim num,
    StoredPreparation.empty_pair_dimension p.vertex_count _ _ _ dim own,
    codes_rep_extension ext (global_large I b) _ _ p.codes,ext⟩

def scores (I : Instance) (b : Nat) (c : Component) (pad neg : Bool) : Scatter.Matrices (Bridge.vertices I).length :=
  (GraphBit.scatterPreparation I b (buildCache I).value c pad neg (Bridge.vertices I) rfl).value

theorem produce_semantics (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    let p := CandidateArena.prepareStored I b fit c
    let result := (produce I b fit c pad neg).1
    PairRep result.heap result.refs dim (scores I b c pad neg) ∧
    result.ptr = zeroWord _ ∧ result.remaining=0 ∧
    Extension p.state.heap result.heap ∧ result.header=p.indexRef ∧
    ∃ trail P, Traversed result.heap (global_large I b) p.state.ptr result.ptr trail ∧
      trail.map Prod.snd=CandidateArena.reference I c ∧
      PairRep result.heap result.owners dim P ∧ Owned I b c pad neg result.heap trail (scores I b c pad neg) P := by
  let p := CandidateArena.prepareStored I b fit c
  let s := (seed I b fit c p).1
  let cost := (seed I b fit c p).2
  obtain ⟨num,own,codes,ext⟩ := seed_rep I b fit c p dim
  have len : s.remaining=(CandidateArena.reference I c).length := p.count_eq
  have result := run_prefix I b fit dim c pad neg (CandidateArena.reference I c) [] s (by omega) cost
    _ _ num own [] (owned_empty I b c pad neg s.heap []) (by simpa only [List.append_nil] using codes)
  have target : (GraphBit.scatterLoop I b (buildCache I).value c pad neg (Bridge.vertices I) rfl
      (CandidateArena.reference I c) (Scatter.empty _)).value=scores I b c pad neg := by
    unfold scores GraphBit.scatterPreparation
    rw [CandidateArena.reference_bits I (buildCache I).value c]
  have remain := run_remaining I b fit _ dim c pad neg s.remaining s (Nat.le_refl _) cost
  have extended := run_extension I b fit _ dim c pad neg s.remaining s (Nat.le_refl _) cost
  have header := run_header I b fit _ dim c pad neg s.remaining s (Nat.le_refl _) cost
  have formula : produce I b fit c pad neg =
      run I b fit _ dim c pad neg (CandidateArena.reference I c).length s cost := by
    rw [produce_formula I b fit c pad neg dim]
    change run I b fit _ dim c pad neg s.remaining s cost = _
    rw [len]
  dsimp only
  rw [formula]
  rw [len] at remain extended header
  rw [target] at result
  obtain ⟨numeric,suffix,trail,P,walk,order,owners,valid⟩ := result
  exact ⟨numeric,Loop.codes_nil _ _ _ suffix,by simpa using remain,extension_trans ext extended,
    header,trail,P,walk,order,owners,by simpa only [List.nil_append] using valid⟩

end Ohlc.ProvenancePass
