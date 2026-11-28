import WitnessSchedule.UnitSource
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 950000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction RankedStore

/-- A compact layer record. The score and payload tables are shared by pointer.
    A child stage is encoded by a presence bit and a word. -/
def layerFields {q : Nat} (large : 12<2^q) (prev score payload stage count kind : Word q)
    (left right : Option (Word q)) : StoredPreparation.Fields q :=
  ⟨prev,count,score,payload,stage,left.getD (zeroWord q),right.getD (zeroWord q),
    StoredPreparation.flagWord large left.isSome,StoredPreparation.flagWord large right.isSome,
    kind,zeroWord q,zeroWord q⟩

def unitFields {q : Nat} (large : 12<2^q) (f : StoredPreparation.Fields q) : StoredPreparation.Fields q :=
  layerFields large (zeroWord q) f.one f.cache (zeroWord q) ⟨1,by omega⟩ ⟨1,by omega⟩ none none

def unitStore {q : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (room : H.next+1<2^q) : Action q (Word q) :=
  let f := MatrixStore.loadPrepared H p space
  let record := StoredPreparation.store H space (unitFields large f.value) room
  ⟨record.value,record.heap,f.bitOperations+record.bitOperations+20*fee q⟩

theorem unit_store_spec {q : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (room : H.next+1<2^q) :
    let out := unitStore H large space p room
    let f := unitFields large (MatrixStore.loadPrepared H p space).value
    StoredPreparation.Node out.heap out.value space f ∧
    (MatrixStore.loadPrepared out.heap out.value space).value=f ∧
    Extension H out.heap ∧ out.heap.next=H.next+1 ∧
    out.heap.allocatedWords=H.allocatedWords+14 ∧ out.bitOperations≤117*fee q := by
  let f := (MatrixStore.loadPrepared H p space).value
  have node := StoredPreparation.store_node H space (unitFields large f) room
  have exact := MatrixStore.load_prepared_exact _ _ _ _ node
  have cost := StoredPreparation.store_cost H space (unitFields large f) room
  dsimp only [unitStore]
  refine ⟨node,exact,StoredPreparation.store_extension H space _ room,StoredPreparation.store_next H space _ room,
    StoredPreparation.store_words H space _ room,?_⟩
  rw [MatrixStore.load_prepared_cost]
  dsimp only [f] at cost
  omega

def readUnit {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (Option (Witness.Node n (Ref n))) :=
  let f := MatrixStore.loadPrepared H p space
  let pick := ProvenancePass.readLeaf H large (duplicate f.value.zero) (duplicate f.value.one) dim true i j
  ⟨pick.value.map (fun (_,e,w) => ⟨i,j,f.value.count.val,w,.edge e⟩),
    f.bitOperations+pick.bitOperations+16*fee q⟩

theorem read_unit_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (readUnit H large space p dim i j).bitOperations≤108*fee q := by
  let f := MatrixStore.loadPrepared H p space
  have h := ProvenancePass.read_leaf_cost H large (duplicate f.value.zero) (duplicate f.value.one) dim true i j
  dsimp only [readUnit]
  rw [MatrixStore.load_prepared_cost]
  dsimp only [f] at h
  omega

theorem zero_heap_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (executeZero I b fit c pad neg).heap.next≤12600*(N I+1)^4 := by
  let z := executeRanked I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  have path : (executeZero I b fit c pad neg).heap.next=z.heap.next+2*r.size+1 :=
    (zero_boundary_root I b fit c pad neg).2.2.2.2.2.1
  rw [path]
  exact path_room_poly (N I+1) r.size (execute I b fit c pad neg).heap.next z.heap.next (by omega)
    (result_size I b c r) (prepared_next_bound I b fit c pad neg)
    (ranked_boundary_root I b fit c pad neg).2.2.2.1

theorem unit_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (executeZero I b fit c pad neg).heap.next+1<2^(globalWidth I b) := by
  have heap := zero_heap_bound I b fit c pad neg
  have cap := quartic_capacity I b
  have pos := Nat.one_le_pow 4 (N I+1) (by omega)
  omega

structure UnitHandles (q : Nat) where
  zero : ZeroHandles q
  unit : Word q

def executeUnit (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (UnitHandles (globalWidth I b)) :=
  let z := executeZero I b fit c pad neg
  let u := unitStore z.heap (global_large I b) (StoredPreparation.record_space I b) z.value.boundary
    (unit_room I b fit c pad neg)
  ⟨⟨z.value,u.value⟩,u.heap,z.bitOperations+u.bitOperations+8*fee (globalWidth I b)⟩

theorem exact_unit_matrix {n : Nat} (d : Source n)
    (point : ∀i j, pickWeight (d.pick true i j)=entries d.one i j) (stage : Nat) :
    (freshRoots stage 1 (unit d)).matrix=d.one := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  let a : Fin n := ⟨i,hi⟩
  let b : Fin n := ⟨j,hj⟩
  change entries (freshRoots stage 1 (unit d)).matrix a b=entries d.one a b
  rw [Roots.matrix,entries_tabulate,fresh_roots_cell,unit_cell]
  have eq := point a b
  cases picked : d.pick true a b <;> simpa [picked,rootWeight,pickWeight] using eq

theorem unit_numeric_actual (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    (freshRoots 0 1 (unit d)).matrix=d.one := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  have transfer {n m : Nat} (eq : n=m) (d : Source n)
      (h : ∀i j : Fin m, pickWeight ((cast (congrArg Source eq) d).pick true i j)=
        entries (cast (congrArg Source eq) d).one i j) :
      (freshRoots 0 1 (unit d)).matrix=d.one := by
    subst m
    exact exact_unit_matrix d h 0
  apply transfer r.canonical d
  have ok := complete_source_correct I b fit c pad neg
  intro i j
  rw [ok.weight,ok.one,entries_tabulate]
  rfl

attribute [local irreducible] ProvenancePass.complete executeZero MatrixStore.loadPrepared
  WitnessIntegration.sourceOf ProvenancePass.readLeaf unitStore

theorem unit_reader_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (p : Word q) (dim : Dimension q n) (d : Source n) (x : StoredPreparation.Fields q)
    (record : (MatrixStore.loadPrepared H p sp).value=unitFields large x)
    (read : ∀i j : Fin n, (ProvenancePass.readLeaf H large (duplicate x.one) (duplicate x.cache)
      dim true i j).value.map (fun (_,e,w) => (e,w))=d.pick true i j) (i j : Fin n) :
    (readUnit H large sp p dim i j).value=(unit d)[i][j] := by
  dsimp only [readUnit]
  rw [record,unit_cell]
  dsimp only [unitFields,layerFields]
  rw [←read i j,Option.map_map]
  rfl

theorem unit_compose_charge (z u F : Nat) (h : u≤117*F) :
    z+u+8*F≤z+125*F := by omega

theorem actual_unit_layer (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let z := executeZero I b fit c pad neg
    let out := executeUnit I b fit c pad neg
    let f := (MatrixStore.loadPrepared out.heap out.value.unit (StoredPreparation.record_space I b)).value
    out.value.zero=z.value ∧ Extension z.heap out.heap ∧ out.value.unit.val<out.heap.next ∧
    f=unitFields (global_large I b) (MatrixStore.loadPrepared z.heap z.value.boundary (StoredPreparation.record_space I b)).value ∧
    MatrixRep out.heap f.zero r.dimension (freshRoots 0 1 (unit d)).matrix ∧
    (∀i j : Fin r.size, (readUnit out.heap (global_large I b) (StoredPreparation.record_space I b)
        out.value.unit r.dimension i j).value=(unit d)[i][j]) ∧
    out.heap.next=z.heap.next+1 ∧ out.heap.allocatedWords=z.heap.allocatedWords+14 ∧
    out.bitOperations≤z.bitOperations+125*fee (globalWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let z := executeZero I b fit c pad neg
  let sp := StoredPreparation.record_space I b
  let x := (MatrixStore.loadPrepared z.heap z.value.boundary sp).value
  let u := unitStore z.heap (global_large I b) sp z.value.boundary (unit_room I b fit c pad neg)
  have spec := unit_store_spec z.heap (global_large I b) sp z.value.boundary (unit_room I b fit c pad neg)
  have numeric : MatrixRep u.heap x.one r.dimension d.one := by
    have matrix : MatrixRep z.heap x.one r.dimension d.one := (stored_zero_tables I b fit c pad neg).1.matrices.one
    exact matrix_rep_extension spec.2.2.1 _ _ _ matrix
  have load : (MatrixStore.loadPrepared u.heap u.value sp).value=unitFields (global_large I b) x := spec.2.1
  have frame : Extension z.heap u.heap := spec.2.2.1
  have values := unit_reader_exact u.heap (global_large I b) sp u.value r.dimension d x load
    (zero_unit_value I b fit c pad neg frame)
  dsimp only [executeUnit]
  refine ⟨rfl,spec.2.2.1,spec.1.live,spec.2.1,?_,values,spec.2.2.2.1,spec.2.2.2.2.1,?_⟩
  · rw [load,unit_numeric_actual I b fit c pad neg]
    exact numeric
  · have cost : u.bitOperations≤117*fee (globalWidth I b) := spec.2.2.2.2.2
    exact unit_compose_charge z.bitOperations u.bitOperations (fee (globalWidth I b)) cost

theorem actual_unit_node (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let z := executeZero I b fit c pad neg
    let u := executeUnit I b fit c pad neg
    StoredPreparation.Node u.heap u.value.unit (StoredPreparation.record_space I b)
      (unitFields (global_large I b) (MatrixStore.loadPrepared z.heap z.value.boundary (StoredPreparation.record_space I b)).value) := by
  dsimp only [executeUnit]
  exact (unit_store_spec _ _ _ _ (unit_room I b fit c pad neg)).1

end Ohlc.WitnessSchedule

