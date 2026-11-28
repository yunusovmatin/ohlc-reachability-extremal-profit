import WitnessConstruction.Ranked
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration RankedStore
attribute [local irreducible] ProvenancePass.complete fromResult execute MatrixStore.loadPrepared RankedStore.closureExec

structure RankedReady {q : Nat} (H : Heap q) (ptr : Word q) (space : 14<2^q) : Prop where
  dim : Dimension q (MatrixStore.loadPrepared H ptr space).value.count.val
  room : H.next+closureNodes (MatrixStore.loadPrepared H ptr space).value.count.val<2^q
  safe : ClosureSafe H (MatrixStore.loadPrepared H ptr space).value.zero dim

theorem ranked_ready (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := execute I b fit c pad neg
    RankedReady p.heap p.value (StoredPreparation.record_space I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let p := execute I b fit c pad neg
  let sp := StoredPreparation.record_space I b
  let f := (MatrixStore.loadPrepared p.heap p.value sp).value
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  have rep := (boundary_root I b fit c pad neg).1
  have count : f.count.val=r.size := rep.dimension
  have h : ∀ m, m=r.size → Dimension (globalWidth I b) m := by intro m e; subst m; exact r.dimension
  let dim := h f.count.val count
  have capacity : p.heap.next+closureNodes f.count.val<2^(globalWidth I b) := by
    rw [count]
    exact ranked_room I b fit c pad neg
  have safe (m : Nat) (e : m=r.size) (di : Dimension (globalWidth I b) m) :
      ClosureSafe p.heap f.zero di := by
    subst m
    exact ⟨3*2^b,⟨d.zero,rep.matrices.zero,zero_bound_actual I b fit c pad neg⟩,
      close_data_actual I b c neg r⟩
  exact ⟨dim,capacity,safe f.count.val count dim⟩

/-- Output references are the original boundary object and the new closure. -/
def executeRanked (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (Word (globalWidth I b) × Word (globalWidth I b)) :=
  let p := execute I b fit c pad neg
  let f := MatrixStore.loadPrepared p.heap p.value (StoredPreparation.record_space I b)
  let good := ranked_ready I b fit c pad neg
  let z := closureExec p.heap (global_large I b) good.dim f.value.zero f.value.labels good.room good.safe
  ⟨(p.value,z.value),z.heap,p.bitOperations+f.bitOperations+z.bitOperations+28*fee (globalWidth I b)⟩

theorem execute_ranked_formula (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := execute I b fit c pad neg
    let f := MatrixStore.loadPrepared p.heap p.value (StoredPreparation.record_space I b)
    let good := ranked_ready I b fit c pad neg
    let z := closureExec p.heap (global_large I b) good.dim f.value.zero f.value.labels good.room good.safe
    executeRanked I b fit c pad neg=
      ⟨(p.value,z.value),z.heap,p.bitOperations+f.bitOperations+z.bitOperations+28*fee (globalWidth I b)⟩ := rfl

attribute [local irreducible] executeRanked

theorem ranked_charge (n F P Z : Nat) (h : Z≤1024*(n+1)^3*F) :
    P+44*F+Z+28*F≤P+(1024*(n+1)^3+72)*F := by
  simp only [Nat.add_mul]
  omega

theorem ranked_join {q n M : Nat} (p z : Action q (Word q)) (cost : Nat) (eq : cost=44*fee q)
    (dim : Dimension q n) (D : Dense n)
    (facts : MatrixRep z.heap z.value dim D ∧ Extension p.heap z.heap ∧
      z.heap.next≤p.heap.next+closureNodes n ∧ z.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint n ∧
      MatrixValid z.heap z.value dim (n*M) ∧ z.bitOperations≤1024*(n+1)^3*fee q)
    (cap : z.heap.next<2^q) :
    let out : Action q (Word q×Word q) :=
      ⟨(p.value,z.value),z.heap,p.bitOperations+cost+z.bitOperations+28*fee q⟩
    out.value.1=p.value ∧ Extension p.heap out.heap ∧ MatrixRep out.heap out.value.2 dim D ∧
    out.heap.next≤p.heap.next+closureNodes n ∧ out.heap.next<2^q ∧
    out.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint n ∧
    MatrixValid out.heap out.value.2 dim (n*M) ∧
    out.bitOperations≤p.bitOperations+(1024*(n+1)^3+72)*fee q := by
  rw [eq]
  exact ⟨rfl,facts.2.1,facts.1,facts.2.2.1,cap,facts.2.2.2.1,facts.2.2.2.2.1,
    ranked_charge n (fee q) p.bitOperations z.bitOperations facts.2.2.2.2.2⟩

theorem ranked_boundary_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := execute I b fit c pad neg
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let out := executeRanked I b fit c pad neg
    out.value.1=p.value ∧ Extension p.heap out.heap ∧
    MatrixRep out.heap out.value.2 r.dimension (sourceClosure d) ∧
    out.heap.next≤p.heap.next+closureNodes r.size ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint r.size ∧
    MatrixValid out.heap out.value.2 r.dimension (r.size*(3*2^b)) ∧
    out.bitOperations≤p.bitOperations+(1024*(r.size+1)^3+72)*fee (globalWidth I b) := by
  let p := execute I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let f := MatrixStore.loadPrepared p.heap p.value (StoredPreparation.record_space I b)
  let good := ranked_ready I b fit c pad neg
  let z := closureExec p.heap (global_large I b) good.dim f.value.zero f.value.labels good.room good.safe
  have rep : Realises I b r.dimension d p.heap p.value := (boundary_root I b fit c pad neg).1
  have count : f.value.count.val=r.size := rep.dimension
  have matrix : MatrixRep p.heap f.value.zero r.dimension d.zero := rep.matrices.zero
  have labels : RankRep p.heap f.value.labels d.ranks.toList
      (by simp only [Vector.length_toList]; exact rank_space_for_dim r.dimension) 4 := rep.ranks
  have weights : MatrixBound (3*2^b) d.zero := zero_bound_actual I b fit c pad neg
  have data : (r.size+1)*(3*2^b)<2^(globalWidth I b) := close_data_actual I b c neg r
  have facts := close_cast (q:=globalWidth I b) (n:=r.size) (m:=f.value.count.val)
    p.heap (global_large I b) f.value.zero f.value.labels count r.dimension good.dim good.room
    d (3*2^b) matrix labels weights data good.safe
  have next : z.heap.next≤p.heap.next+closureNodes r.size := facts.2.2.1
  have room : p.heap.next+closureNodes r.size<2^(globalWidth I b) := ranked_room I b fit c pad neg
  have cap : z.heap.next<2^(globalWidth I b) := Nat.lt_of_le_of_lt next room
  dsimp only
  rw [execute_ranked_formula]
  have load : f.bitOperations=44*fee (globalWidth I b) := MatrixStore.load_prepared_cost _ _ _
  exact ranked_join (q:=globalWidth I b) (n:=r.size) (M:=3*2^b) p z f.bitOperations load
    r.dimension (sourceClosure d) facts cap

end Ohlc.WitnessConstruction

