import WitnessFinish.SelectExact
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Efficient Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration Arena
attribute [local irreducible] ProvenancePass.complete executeRanked WitnessIntegration.sourceOf loadPrepared runBudget

theorem power_zero_table {n : Nat} (p : Pool n) (r : Roots n) (t : Nat) :
    (Witness.power p r t).pool.zero=p.zero := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t=0
    · subst t
      rw [Witness.power,dif_pos rfl]
      rfl
    · have lt : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have same := ih (t/2) lt
      rw [Witness.power,dif_neg h]
      dsimp only
      split <;> exact same

theorem core_zero_table {n : Nat} (d : Source n) (t : Nat) : (core d t).pool.zero=zeroTable d := by
  unfold core
  split
  · rfl
  · rw [power_zero_table]
    rfl

theorem core_cells_cast {n m : Nat} (eq : n=m) (d : Source n) (t : Nat)
    (valid : CellsValid (core (cast (congrArg Source eq) d) t)) : CellsValid (core d t) := by
  subst m
  exact valid

theorem actual_cells_valid (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) (t : Nat) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    CellsValid (core d t) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  exact core_cells_cast r.canonical d t
    (core_correct I c pad neg _ (complete_source_correct I b fit c pad neg) t).2

theorem path_rep_at_zero (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let z := executeZero I b fit c pad neg
    ∃ D, MatrixRep z.heap z.value.paths r.dimension D := by
  let p := execute I b fit c pad neg
  let z := executeRanked I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let f := loadPrepared z.heap z.value.1 (StoredPreparation.record_space I b)
  let ready := path_ready I b fit c pad neg
  let paths := storePaths z.heap (global_large I b) f.value.zero z.value.2 ready.dim ready.room
  have sem := ranked_boundary_root I b fit c pad neg
  have rep := (boundary_root I b fit c pad neg).1
  have eq : f.value=(loadPrepared p.heap p.value (StoredPreparation.record_space I b)).value :=
    zero_loaded I b fit c pad neg
  have count : f.value.count.val=r.size := (congrArg (fun x => x.count.val) eq).trans rep.dimension
  have a : MatrixRep z.heap f.value.zero r.dimension d.zero := by
    rw [congrArg StoredPreparation.Fields.zero eq]
    exact matrix_rep_extension sem.2.1 _ _ _ rep.matrices.zero
  have abstract {q n m : Nat} (eq : m=n) (H : Heap q) (large : 12<2^q) (a z : Word q)
      (dm : Dimension q m) (dn : Dimension q n) (room : H.next+2*m+1<2^q)
      (A Z : Dense n) (ar : MatrixRep H a dn A) (zr : MatrixRep H z dn Z) :
      let out := storePaths H large a z dm room
      ∃ D, MatrixRep out.heap out.value dn D := by
    subst n
    exact ⟨_,path_table_rep H large a z dm room A Z ar zr⟩
  dsimp only [executeZero]
  exact abstract count z.heap (global_large I b) f.value.zero z.value.2 ready.dim r.dimension ready.room
    d.zero (sourceClosure d) a sem.2.2.1

theorem read_path_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (p z : Word q) (dim : Dimension q n) (P Z : Dense n)
    (pr : MatrixRep H p dim P) (zr : MatrixRep H z dim Z) (i j : Fin n) :
    (readPath J p z dim i j).value=(readPath H p z dim i j).value := by
  have pv := (read_cell_value J p dim P (matrix_rep_extension ext _ _ _ pr) i j).trans
    (read_cell_value H p dim P pr i j).symm
  have zv := (read_cell_value J z dim Z (matrix_rep_extension ext _ _ _ zr) i j).trans
    (read_cell_value H z dim Z zr i j).symm
  simp only [readPath,pv,zv]

structure Ready {q n : Nat} (H : Heap q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (d : Source n) (t : Nat) : Prop where
  count : (loadPrepared H x.zero.boundary sp).value.count.val=n
  endpoints : (readEndpoints H x.zero.boundary sp dim).value=(d.start,d.finish)
  pathLive : x.zero.paths.val<H.next
  closureLive : x.zero.closure.val<H.next
  path : ∀ i j : Fin n, (readPath H x.zero.paths x.zero.closure dim i j).value=
    (core d t).pool.zero.lookup (pathKey i j)

theorem actual_ready (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let x := runBudget I b fit c pad neg
    Ready x.heap (StoredPreparation.record_space I b) r.dimension x.value d (budget I.params c) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let x := runBudget I b fit c pad neg
  let z := executeZero I b fit c pad neg
  let sp := StoredPreparation.record_space I b
  let t := budget I.params c
  have root := original_query_root I b fit c pad neg
  have same : x.value.zero=z.value := root.1
  have ext : Extension z.heap x.heap := root.2.1
  have pre := zero_boundary_root I b fit c pad neg
  have bLive : z.value.boundary.val<z.heap.next := by
    rw [pre.1]
    exact Nat.lt_of_lt_of_le (boundary_live I b fit c pad neg) pre.2.2.1.next
  have prev := stored_zero_tables I b fit c pad neg
  have real := realises_frame I b r.dimension d z.value.boundary ext bLive prev.1
  obtain ⟨P,paths⟩ := path_rep_at_zero I b fit c pad neg
  have scores : MatrixRep z.heap z.value.closure r.dimension (sourceClosure d) := pre.2.2.2.1
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [same]
    exact real.dimension
  · rw [same]
    exact real.endpoints
  · rw [same]
    exact Nat.lt_of_lt_of_le paths.live ext.next
  · rw [same]
    exact Nat.lt_of_lt_of_le scores.live ext.next
  · intro i j
    rw [same,read_path_frame ext _ _ r.dimension _ _ paths scores,core_zero_table]
    exact prev.2 i j

end Ohlc.WitnessFinish
