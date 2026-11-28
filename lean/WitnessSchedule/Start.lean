import WitnessSchedule.Steps
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction MatrixStore
attribute [local irreducible] ProvenancePass.complete executeZero executeUnit WitnessIntegration.sourceOf MatrixStore.loadPrepared

def initialDir {q : Nat} (large : 12<2^q) (ptr : Word q) : Directory q :=
  ⟨ptr,⟨1,by omega⟩⟩

def initialRoot {q : Nat} (large : 12<2^q) (score : Word q) : RootWords q :=
  ⟨score,some (zeroWord q),⟨1,by omega⟩⟩

def zeroRoot {q : Nat} (score : Word q) : RootWords q :=
  ⟨score,none,zeroWord q⟩

theorem zero_score_eq {n : Nat} (d : Source n) (rank : Ranked (entries d.zero) (fun i : Fin n => d.ranks[i.val])) :
    (zeroRoots (zeroTable d)).matrix=sourceClosure d := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let a : Fin n := ⟨i,hi⟩
  let b : Fin n := ⟨j,hj⟩
  change entries (zeroRoots (zeroTable d)).matrix a b=entries (sourceClosure d) a b
  rw [Roots.matrix,entries_tabulate,zero_roots_cell]
  have proof := zero_choice_value d.zero (fun i => d.ranks[i.val]) rank a b
  change pickWeight (zeroChoice d.zero (sourceClosure d) a b)=entries (sourceClosure d) a b at proof
  rw [←proof]
  have paths : (zeroTable d).paths[a][b]=pathData d.zero (sourceClosure d) a b := by
    change (zeroTable d).paths[a.val][b.val]=_
    simp only [zeroTable,zeroPaths,Vector.getElem_ofFn]
    rfl
  rw [paths]
  unfold pathData
  change _=pickWeight (zeroChoice d.zero (sourceClosure d) a b)
  cases h : zeroChoice d.zero (sourceClosure d) a b with
  | none => rfl
  | some p => rcases p with ⟨k,w⟩; cases k <;> rfl

theorem start_dir (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let out := executeUnit I b fit c pad neg
    DirRep out.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension
      (initialDir (global_large I b) out.value.unit) (install (WitnessIntegration.initial d) (unit d) 1).pool := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let z := executeZero I b fit c pad neg
  let out := executeUnit I b fit c pad neg
  let large := global_large I b
  let sp := StoredPreparation.record_space I b
  let f := (MatrixStore.loadPrepared z.heap z.value.boundary sp).value
  have sem := actual_unit_layer I b fit c pad neg
  have node := actual_unit_node I b fit c pad neg
  have layer : LayerRep out.heap large sp out.value.unit r.dimension (unit d) := by
    intro J ext i j
    have eq := load_prepared_exact J out.value.unit sp _ (node_frame ext _ _ _ node)
    dsimp only [readLayer]
    rw [eq]
    change (readUnit J large sp out.value.unit r.dimension i j).value=_
    have fromZ : Extension z.heap J := extension_trans sem.2.1 ext
    exact unit_reader_exact J large sp out.value.unit r.dimension d f eq
      (zero_unit_value I b fit c pad neg fromZ) i j
  have chain : Chain out.heap large sp r.dimension out.value.unit ([]++[unit d]) :=
    .push node rfl rfl layer .empty
  exact ⟨chain,rfl,by have live : out.value.unit.val<out.heap.next := node.live; change 1≤out.heap.next; omega⟩

theorem start_roots (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let out := executeUnit I b fit c pad neg
    let f := (MatrixStore.loadPrepared out.heap out.value.unit (StoredPreparation.record_space I b)).value
    RootRep out.heap r.dimension (initialRoot (global_large I b) f.zero) (install (WitnessIntegration.initial d) (unit d) 1).roots ∧
    RootRep out.heap r.dimension (zeroRoot out.value.zero.closure) (zeroRoots (zeroTable d)) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let out := executeUnit I b fit c pad neg
  have sem := actual_unit_layer I b fit c pad neg
  have z := zero_boundary_root I b fit c pad neg
  have matrix := matrix_rep_extension sem.2.1 _ _ _ z.2.2.2.1
  have sc := zero_score_eq d (rank_for_source I b fit c pad neg)
  refine ⟨⟨sem.2.2.2.2.1,fresh_family 0 1 (unit d),rfl⟩,?_,zero_family _,rfl⟩
  change MatrixRep out.heap out.value.zero.closure r.dimension (zeroRoots (zeroTable d)).matrix
  rw [sc,sem.1]
  exact matrix

end Ohlc.WitnessSchedule

