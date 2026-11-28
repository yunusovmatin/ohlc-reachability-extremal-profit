import StoredPreparation.Run

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def fromPrepared (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c) : State I b c :=
  ⟨p.state.heap,p.indexRef,p.state.ptr,p.state.refs,p.state.remaining,p.state.capacity,
    ⟨p.packet,p.index_rep,p.vertex_count,p.cache_rep,p.vertices_rep⟩,
    ⟨CandidateArena.reference I c,p.count_eq.symm,p.codes,fun _ mem=>mem⟩⟩

/-- The selected stored producer and mandatory consumer, not the old native
    compiler loop. Dimensions and fuel are producer metadata, not native lists. -/
def execute (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) : State I b c × Nat :=
  let p:=CandidateArena.prepareStored I b fit c
  let s:=fromPrepared I b fit c p
  run I b fit p.packet.count.val p.dimension c pad neg s.remaining s (p.cost+32*fee (globalWidth I b))

theorem run_dimension_congr (I : Instance) (b : Nat) (fit : InputFits I b)
    (n m : Nat) (eq : n=m) (dn : Dimension (globalWidth I b) n) (dm : Dimension (globalWidth I b) m)
    (c : Component) (pad neg : Bool) (k : Nat) (s : State I b c) (cost : Nat) :
    run I b fit n dn c pad neg k s cost=run I b fit m dm c pad neg k s cost := by
  subst m
  rfl

theorem execute_formula (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    execute I b fit c pad neg=
      let p:=CandidateArena.prepareStored I b fit c
      let s:=fromPrepared I b fit c p
      run I b fit (Bridge.vertices I).length dim c pad neg s.remaining s (p.cost+32*fee (globalWidth I b)) := by
  exact run_dimension_congr I b fit _ _ (CandidateArena.prepareStored I b fit c).vertex_count
    (CandidateArena.prepareStored I b fit c).dimension dim c pad neg _ _ _

theorem empty_pair_dimension {q n m : Nat} (eq : n=m) (H : Heap q) (refs : Storage.Matrices q)
    (dn : Dimension q n) (dm : Dimension q m) (rep : PairRep H refs dn (Scatter.empty n)) :
    PairRep H refs dm (Scatter.empty m) := by
  subst m
  exact rep

theorem initial_matrix (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    let p:=CandidateArena.prepareStored I b fit c
    let s:=fromPrepared I b fit c p
    PairRep s.heap s.refs dim (Scatter.empty (Bridge.vertices I).length) :=
  empty_pair_dimension (CandidateArena.prepareStored I b fit c).vertex_count _ _
    (CandidateArena.prepareStored I b fit c).dimension dim (CandidateArena.prepareStored I b fit c).matrices

theorem execute_semantics (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) :
    PairRep (execute I b fit c pad neg).1.heap (execute I b fit c pad neg).1.refs dim
      (GraphBit.scatterPreparation I b (buildCache I).value c pad neg (Bridge.vertices I) rfl).value ∧
    (execute I b fit c pad neg).1.ptr=zeroWord (globalWidth I b) ∧
    (execute I b fit c pad neg).1.remaining=0 := by
  let p:=CandidateArena.prepareStored I b fit c
  let s:=fromPrepared I b fit c p
  have len : s.remaining=(CandidateArena.reference I c).length:=p.count_eq
  have source : CodesRep s.heap (global_large I b) s.ptr (CandidateArena.reference I c++[]) := by
    simpa only [List.append_nil] using p.codes
  have result:=run_prefix I b fit dim c pad neg (CandidateArena.reference I c) [] s (by omega)
    (p.cost+32*fee (globalWidth I b)) (Scatter.empty (Bridge.vertices I).length)
    (initial_matrix I b fit c dim) source
  have target : (GraphBit.scatterLoop I b (buildCache I).value c pad neg (Bridge.vertices I) rfl
      (CandidateArena.reference I c) (Scatter.empty (Bridge.vertices I).length)).value=
      (GraphBit.scatterPreparation I b (buildCache I).value c pad neg (Bridge.vertices I) rfl).value := by
    unfold GraphBit.scatterPreparation
    rw [CandidateArena.reference_bits I (buildCache I).value c]
  rw [execute_formula I b fit c pad neg dim]
  change PairRep (run I b fit (Bridge.vertices I).length dim c pad neg s.remaining s _).1.heap
      (run I b fit (Bridge.vertices I).length dim c pad neg s.remaining s _).1.refs dim _ ∧
    (run I b fit (Bridge.vertices I).length dim c pad neg s.remaining s _).1.ptr=_ ∧
    (run I b fit (Bridge.vertices I).length dim c pad neg s.remaining s _).1.remaining=0
  rw [len]
  exact ⟨Loop.pair_target_eq _ _ dim _ _ result.1 target,
    Loop.codes_nil _ _ _ result.2,
    by rw [run_remaining I b fit _ dim c pad neg _ s (by omega)];omega⟩

theorem execute_extension (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Extension (CandidateArena.prepareStored I b fit c).state.heap (execute I b fit c pad neg).1.heap :=
  run_extension I b fit _ (CandidateArena.prepareStored I b fit c).dimension c pad neg
    (CandidateArena.prepareStored I b fit c).state.remaining
    (fromPrepared I b fit c (CandidateArena.prepareStored I b fit c)) (Nat.le_refl _)
    ((CandidateArena.prepareStored I b fit c).cost+32*fee (globalWidth I b))

theorem execute_header (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).1.header=(CandidateArena.prepareStored I b fit c).indexRef :=
  run_header I b fit _ (CandidateArena.prepareStored I b fit c).dimension c pad neg
    (CandidateArena.prepareStored I b fit c).state.remaining
    (fromPrepared I b fit c (CandidateArena.prepareStored I b fit c)) (Nat.le_refl _)
    ((CandidateArena.prepareStored I b fit c).cost+32*fee (globalWidth I b))

end StoredPreparation
end Ohlc
