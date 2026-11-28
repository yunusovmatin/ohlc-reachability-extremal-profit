import WitnessSchedule.Start
import WitnessSchedule.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 280000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Total Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction MatrixStore
attribute [local irreducible] ProvenancePass.complete executeZero executeUnit WitnessIntegration.sourceOf MatrixStore.loadPrepared

theorem original_unit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    MatrixBound (3*2^b) d.one := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  have sem := complete_source_correct I b fit c pad neg
  have canon : MatrixBound (3*2^b) (tabulate (Bridge.adjacency I c pad neg 1)) :=
    zero_and_unit_adjacency_bounded I b fit c pad neg 1
  rw [←sem.one] at canon
  have transport {n m : Nat} (h : n=m) (d : Source n)
      (bound : MatrixBound (3*2^b) (cast (congrArg Source h) d).one) : MatrixBound (3*2^b) d.one := by
    subst m
    exact bound
  exact transport r.canonical d canon

theorem original_zero_root_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    MatrixBound (r.size*(3*2^b)) (zeroRoots (zeroTable d)).matrix := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  change MatrixBound (r.size*(3*2^b)) (zeroRoots (zeroTable d)).matrix
  rw [zero_score_eq d (rank_for_source I b fit c pad neg)]
  have cl := closure_work_value d.zero d.ranks
  change (closureWork d.zero d.ranks).value=sourceClosure d at cl
  rw [←cl]
  exact closure_bounded d.zero d.ranks (zero_bound_actual I b fit c pad neg)

theorem original_count (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let u := executeUnit I b fit c pad neg
    (MatrixStore.loadPrepared u.heap u.value.zero.boundary (StoredPreparation.record_space I b)).value.count.val=r.size := by
  let r := ProvenancePass.complete I b fit c pad neg
  let u := executeUnit I b fit c pad neg
  let z := executeZero I b fit c pad neg
  have sem := actual_unit_layer I b fit c pad neg
  have zr := (stored_zero_tables I b fit c pad neg).1
  have original : (MatrixStore.loadPrepared z.heap z.value.boundary (StoredPreparation.record_space I b)).value.count.val=r.size := zr.dimension
  have live : z.value.boundary.val<z.heap.next := by
    have old := zero_boundary_root I b fit c pad neg
    rw [old.1]
    exact Nat.lt_of_lt_of_le (boundary_live I b fit c pad neg) old.2.2.1.next
  have eq := load_frame sem.2.1 z.value.boundary live (StoredPreparation.record_space I b)
  change (MatrixStore.loadPrepared u.heap u.value.zero.boundary (StoredPreparation.record_space I b)).value.count.val=r.size
  rw [sem.1,eq,original]

theorem t_fits (I : Instance) (b t : Nat) (small : t≤I.params.K) : t<2^(globalWidth I b) := by
  apply Nat.lt_of_le_of_lt small
  apply nat_magnitude_of_width
  rw [quota_width]
  dsimp only [globalWidth,combinedWidth]
  omega

theorem zero_root_actual (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let z := executeZero I b fit c pad neg
    RootRep z.heap r.dimension (zeroRoot z.value.closure) (zeroRoots (zeroTable d)) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let z := executeZero I b fit c pad neg
  refine ⟨?_,zero_family _,rfl⟩
  change MatrixRep z.heap z.value.closure r.dimension (zeroRoots (zeroTable d)).matrix
  rw [zero_score_eq d (rank_for_source I b fit c pad neg)]
  exact (zero_boundary_root I b fit c pad neg).2.2.2.1

end Ohlc.WitnessSchedule
