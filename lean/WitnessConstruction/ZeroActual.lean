import WitnessConstruction.RankedActual
import WitnessConstruction.PathTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration RankedStore
attribute [local irreducible] ProvenancePass.complete execute executeRanked MatrixStore.loadPrepared storePaths

theorem load_frame {q : Nat} {H J : Heap q} (ext : Extension H J) (p : Word q)
    (live : p.val<H.next) (space : 14<2^q) :
    (MatrixStore.loadPrepared J p space).value=(MatrixStore.loadPrepared H p space).value := by
  simp only [MatrixStore.loadPrepared,MatrixStore.loadField,readWord,ext.frame p live]

theorem realises_frame (I : Instance) (b : Nat) {n : Nat} (dim : Dimension (globalWidth I b) n)
    (d : Source n) {H J : Heap (globalWidth I b)} (p : Word (globalWidth I b))
    (ext : Extension H J) (live : p.val<H.next) (rep : Realises I b dim d H p) :
    Realises I b dim d J p := by
  let space := StoredPreparation.record_space I b
  let f := (MatrixStore.loadPrepared H p space).value
  let D : Scatter.Matrices n := ⟨d.zero,d.one⟩
  have frame := load_frame ext p live space
  have mats : PairRep H ⟨f.zero,f.one⟩ dim D := rep.matrices
  have newMats : PairRep J ⟨f.zero,f.one⟩ dim D := Preparation1A.pack_matrix_pair H J ext _ dim D mats
  obtain ⟨P,owners,payload⟩ := rep.owners
  have newOwners := Preparation1A.pack_matrix_pair H J ext ⟨f.index,f.cache⟩ dim P owners
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have h := rep.endpoints
    dsimp only [readEndpoints] at h ⊢
    rw [frame]
    exact h
  · intro i j
    have h := rep.edges i j
    dsimp only [readZeroEdge] at h ⊢
    rw [frame]
    have matchRead := zero_read_same ext (global_large I b) dim ⟨f.zero,f.one⟩ ⟨f.zero,f.one⟩
      ⟨f.index,f.cache⟩ ⟨f.index,f.cache⟩ D P mats owners newMats newOwners payload i j
    exact (congrArg (Option.map (fun (_,e,w) => (⟨i,j,0,w,.edge e⟩ : Witness.Node n (ZeroKey n)))) matchRead).trans h
  · rw [frame]
    exact rep.dimension
  · rw [frame]
    exact newMats
  · rw [frame]
    exact StoredPreparation.rank_rep_extension ext f.labels d.ranks.toList _ 4 rep.ranks
  · rw [frame]
    exact ⟨P,newOwners,payload_frame ext (global_large I b) D P payload⟩

theorem rank_for_source (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    Ranked (entries d.zero) (fun (i : Fin r.size) => d.ranks[i.val]) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  have sem := complete_source_correct I b fit c pad neg
  have transRank {n m : Nat} (e : n=m) (d : Source n)
      (h : Ranked (entries (cast (congrArg Source e) d).zero) (fun i => (cast (congrArg Source e) d).ranks[i])) :
      Ranked (entries d.zero) (fun (i : Fin n) => d.ranks[i.val]) := by subst m; exact h
  apply transRank r.canonical d
  rw [sem.zero,sem.ranks]
  exact actual_zero_ranked I c pad neg

theorem path_room_poly (A n p z : Nat) (pos : 0<A) (dim : n≤32*A^2) (start : p≤9100*A^3)
    (used : z≤p+closureNodes n) : z+2*n+1≤12600*A^4 := by
  have cap := close_room_polynomial A n p pos dim start
  have power := Nat.pow_le_pow_right pos (show 2≤4 by decide)
  have one : 1≤A^4 := Nat.one_le_pow _ _ pos
  omega

theorem prepared_next_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).heap.next≤9100*(N I+1)^3 := by
  let r := ProvenancePass.complete I b fit c pad neg
  have old : r.state.heap.next≤9008*(N I+1)^3 :=
    (ProvenancePass.full_provenance_root I b fit c pad neg).2.2.2.2.2.2.1
  have nxt : (execute I b fit c pad neg).heap.next=r.state.heap.next+2*r.size+4 := by
    rw [execute_heap]
    exact (actual_frame I b fit c pad neg r (boundary_room I b fit c pad neg)).2.1
  have size := result_size I b c r
  have pos : 0<N I+1 := by omega
  have two := Nat.pow_le_pow_right pos (show 2≤3 by decide)
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ pos
  omega

theorem zero_loaded (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := execute I b fit c pad neg
    let out := executeRanked I b fit c pad neg
    (MatrixStore.loadPrepared out.heap out.value.1 (StoredPreparation.record_space I b)).value=
      (MatrixStore.loadPrepared p.heap p.value (StoredPreparation.record_space I b)).value := by
  let h := ranked_boundary_root I b fit c pad neg
  dsimp only
  rw [h.1]
  exact load_frame h.2.1 _ (boundary_live I b fit c pad neg) _

structure PathReady {q : Nat} (H : Heap q) (p : Word q) (space : 14<2^q) : Prop where
  dim : Dimension q (MatrixStore.loadPrepared H p space).value.count.val
  room : H.next+2*(MatrixStore.loadPrepared H p space).value.count.val+1<2^q

theorem path_ready (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let out := executeRanked I b fit c pad neg
    PathReady out.heap out.value.1 (StoredPreparation.record_space I b) := by
  let p := execute I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let out := executeRanked I b fit c pad neg
  let n := (MatrixStore.loadPrepared out.heap out.value.1 (StoredPreparation.record_space I b)).value.count.val
  have rp := boundary_root I b fit c pad neg
  have count : n=r.size := by dsimp only [n,out]; rw [zero_loaded]; exact rp.1.dimension
  have dim : Dimension (globalWidth I b) n := by rw [count]; exact r.dimension
  have size := result_size I b c r
  have poly := path_room_poly (N I+1) r.size p.heap.next out.heap.next (by omega) size
    (prepared_next_bound I b fit c pad neg) (ranked_boundary_root I b fit c pad neg).2.2.2.1
  have max := quartic_capacity I b
  have room : out.heap.next+2*n+1<2^(globalWidth I b) := by rw [count]; omega
  exact ⟨dim,room⟩

structure ZeroHandles (q : Nat) where
  boundary : Word q
  closure : Word q
  paths : Word q

/-- One producer, one ranked closure and one dense path-table construction. -/
def executeZero (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (ZeroHandles (globalWidth I b)) :=
  let z := executeRanked I b fit c pad neg
  let f := MatrixStore.loadPrepared z.heap z.value.1 (StoredPreparation.record_space I b)
  let ready := path_ready I b fit c pad neg
  let paths := storePaths z.heap (global_large I b) f.value.zero z.value.2 ready.dim ready.room
  ⟨⟨z.value.1,z.value.2,paths.value⟩,paths.heap,z.bitOperations+f.bitOperations+paths.bitOperations+12*fee (globalWidth I b)⟩

theorem stored_path_cast {q n m : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (eq : m=n) (dim : Dimension q n) (dim' : Dimension q m) (room : H.next+2*m+1<2^q)
    (d : Source n) (rank : Ranked (entries d.zero) (fun i : Fin n => d.ranks[i.val]))
    (av : MatrixRep H a dim d.zero) (zv : MatrixRep H z dim (sourceClosure d)) :
    let out := storePaths H large a z dim' room
    Extension H out.heap ∧ out.heap.next=H.next+2*n+1 ∧
    out.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 ∧
    out.bitOperations≤(60*n*n*n+60*n*n+46*n+22)*fee q ∧
    (∀i j : Fin n, (readPath out.heap out.value z dim i j).value=(zeroTable d).lookup (pathKey i j)) := by
  subst m
  obtain ⟨ext,next,words,cost⟩ := path_table_bound H large a z dim room
  refine ⟨ext,next,words,cost,?_⟩
  intro i j
  have h := path_table_exact H large a z dim room d.zero _ rank av zv i j
  simpa [zeroTable,zeroPaths,ZeroTable.lookup,pathKey] using h

theorem path_join_charge (n F z p : Nat) (cost : p≤(60*n*n*n+60*n*n+46*n+22)*F) :
    z+44*F+p+12*F≤z+(60*n*n*n+60*n*n+46*n+78)*F := by
  simp only [Nat.add_mul] at cost ⊢
  omega

theorem zero_boundary_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p := execute I b fit c pad neg
    let z := executeRanked I b fit c pad neg
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let out := executeZero I b fit c pad neg
    out.value.boundary=p.value ∧ out.value.closure=z.value.2 ∧
    Extension p.heap out.heap ∧
    MatrixRep out.heap out.value.closure r.dimension (sourceClosure d) ∧
    (∀i j : Fin r.size, (readPath out.heap out.value.paths out.value.closure r.dimension i j).value=
      (zeroTable d).lookup (pathKey i j)) ∧
    out.heap.next=z.heap.next+2*r.size+1 ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint r.size+r.size*(2*r.size+6)+r.size+2 ∧
    out.bitOperations≤z.bitOperations+(60*r.size*r.size*r.size+60*r.size*r.size+46*r.size+78)*fee (globalWidth I b) := by
  let p := execute I b fit c pad neg
  let z := executeRanked I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let f := MatrixStore.loadPrepared z.heap z.value.1 (StoredPreparation.record_space I b)
  let ready := path_ready I b fit c pad neg
  let paths := storePaths z.heap (global_large I b) f.value.zero z.value.2 ready.dim ready.room
  have sem := ranked_boundary_root I b fit c pad neg
  have rep := (boundary_root I b fit c pad neg).1
  have eq : f.value=(MatrixStore.loadPrepared p.heap p.value (StoredPreparation.record_space I b)).value :=
    zero_loaded I b fit c pad neg
  have count : f.value.count.val=r.size := (congrArg (fun x => x.count.val) eq).trans rep.dimension
  have a : MatrixRep z.heap f.value.zero r.dimension d.zero := by
    rw [congrArg StoredPreparation.Fields.zero eq]
    exact matrix_rep_extension sem.2.1 _ _ _ rep.matrices.zero
  obtain ⟨ext,next,words,cost,value⟩ := stored_path_cast z.heap (global_large I b) f.value.zero z.value.2
    count r.dimension ready.dim ready.room d (rank_for_source I b fit c pad neg) a sem.2.2.1
  have cap : paths.heap.next<2^(globalWidth I b) := by
    change paths.heap.next=z.heap.next+2*r.size+1 at next
    rw [next,←count]
    exact ready.room
  have newScore := matrix_rep_extension ext z.value.2 r.dimension (sourceClosure d) sem.2.2.1
  have alloc : paths.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint r.size+r.size*(2*r.size+6)+r.size+2 := by
    change paths.heap.allocatedWords=z.heap.allocatedWords+r.size*(2*r.size+6)+r.size+2 at words
    rw [words]
    have h : z.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint r.size := sem.2.2.2.2.2.1
    omega
  dsimp only [executeZero]
  refine ⟨sem.1,rfl,extension_trans sem.2.1 ext,newScore,value,next,cap,alloc,?_⟩
  have h : f.bitOperations=44*fee (globalWidth I b) := MatrixStore.load_prepared_cost _ _ _
  have proof := path_join_charge r.size (fee (globalWidth I b)) z.bitOperations paths.bitOperations cost
  rw [←h] at proof
  exact proof

theorem stored_zero_tables (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let out := executeZero I b fit c pad neg
    Realises I b r.dimension d out.heap out.value.boundary ∧
    (∀i j : Fin r.size, (readPath out.heap out.value.paths out.value.closure r.dimension i j).value=
      (zeroTable d).lookup (pathKey i j)) := by
  let p := execute I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let out := executeZero I b fit c pad neg
  have sem := zero_boundary_root I b fit c pad neg
  have rep : Realises I b r.dimension d p.heap p.value := (boundary_root I b fit c pad neg).1
  refine ⟨?_,sem.2.2.2.2.1⟩
  change Realises I b r.dimension d out.heap out.value.boundary
  rw [sem.1]
  exact realises_frame I b r.dimension d p.value sem.2.2.1 (boundary_live I b fit c pad neg) rep

end Ohlc.WitnessConstruction

