import WitnessIntegration
import RankedStore.ActualClosure
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration

/-- The distinguished invalid endpoint is the dimension itself. -/
def endpointWord {q n : Nat} (dim : Dimension q n) (x : Word q) : Word q :=
  if x.val<n then x else ⟨n, by unfold Dimension at dim; omega⟩

theorem endpoint_value {q n : Nat} (dim : Dimension q n) (x : Word q) :
    checkedIndex n (endpointWord dim x).val=checkedIndex n x.val := by
  by_cases h : x.val<n
  · simp [endpointWord,h]
  · simp [endpointWord,checkedIndex,h]

/-- Fields index and cache are used here as the resource-zero and resource-one
    owner matrix handles. The scores and packed ranks have separate handles. -/
def fields {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (p : IndexPacket q)
    (scores : Storage.Matrices q) (owners0 owners1 labels : Word q)
    (c : Component) (pad neg : Bool) : StoredPreparation.Fields q :=
  ⟨p.vertices,⟨n,by unfold Dimension at dim; omega⟩,scores.zero,scores.one,labels,
    endpointWord dim p.start,endpointWord dim (StoredPreparation.finishIndex p c.terminal),
    owners0,owners1,StoredPreparation.componentWord large c,
    StoredPreparation.flagWord large pad,StoredPreparation.flagWord large neg⟩

theorem copy_next {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) :
    (MatrixStore.copyMatrix H large p dim room).heap.next=H.next+2*n+1 :=
  MatrixStore.materialise_next H large dim room _

theorem copy_words {q n : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) :
    (MatrixStore.copyMatrix H large p dim room).heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 :=
  MatrixStore.materialise_words H large dim room _

attribute [local irreducible] MatrixStore.copyMatrix StoredPreparation.store MatrixStore.loadPrepared

/-- Write both words of every owner cell, including absent cells, and store a
    fresh outer and its rows. The pointed-to Code packets are immutable and shared. -/
def pack {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (p : IndexPacket q) (scores owners : Storage.Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (room : H.next+2*n+2<2^q) : Action q (Word q) :=
  let m := MatrixStore.copyMatrix H large owners.zero dim (by omega)
  let f := fields large dim p scores m.value owners.one labels c pad neg
  let s := StoredPreparation.store m.heap space f (by
    dsimp only [m]
    rw [copy_next]
    omega)
  ⟨s.value,s.heap,m.bitOperations+s.bitOperations+32*fee q⟩

theorem pack_frame {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (p : IndexPacket q) (scores owners : Storage.Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (room : H.next+2*n+2<2^q) :
    let out := pack H large space dim p scores owners labels c pad neg room
    Extension H out.heap ∧ out.heap.next=H.next+2*n+2 ∧
    out.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+16 ∧
    out.bitOperations≤(28*n*n+46*n+107)*fee q := by
  let m := MatrixStore.copyMatrix H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  have hNext : m.heap.next=H.next+2*n+1 := copy_next H large owners.zero dim _
  have hWords : m.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 :=
    copy_words H large owners.zero dim _
  let f := fields large dim p scores m.value owners.one labels c pad neg
  let s := StoredPreparation.store m.heap space f (show m.heap.next+1<2^q by omega)
  have ext := StoredPreparation.store_extension m.heap space f (show m.heap.next+1<2^q by omega)
  have hn := StoredPreparation.store_next m.heap space f (show m.heap.next+1<2^q by omega)
  have hw := StoredPreparation.store_words m.heap space f (show m.heap.next+1<2^q by omega)
  have hc := StoredPreparation.store_cost m.heap space f (show m.heap.next+1<2^q by omega)
  have mc := MatrixStore.copy_matrix_cost H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  change m.bitOperations≤_ at mc
  change s.heap.next=_ at hn
  change s.heap.allocatedWords=_ at hw
  change s.bitOperations≤_ at hc
  change Extension H s.heap ∧ s.heap.next=_ ∧ s.heap.allocatedWords=_ ∧ m.bitOperations+s.bitOperations+32*fee q≤_
  refine ⟨extension_trans (MatrixStore.copy_matrix_extension H large owners.zero dim _) ext,by omega,by omega,?_⟩
  simp only [Nat.add_mul] at mc ⊢
  omega

theorem pack_live {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (p : IndexPacket q) (scores owners : Storage.Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (room : H.next+2*n+2<2^q) :
    let out := pack H large space dim p scores owners labels c pad neg room
    out.value.val<out.heap.next := by
  let m := MatrixStore.copyMatrix H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  have hNext : m.heap.next=H.next+2*n+1 := copy_next H large owners.zero dim _
  exact (StoredPreparation.store_node m.heap space
    (fields large dim p scores m.value owners.one labels c pad neg) (show m.heap.next+1<2^q by omega)).live

theorem pack_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (p : IndexPacket q) (scores owners : Storage.Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (room : H.next+2*n+2<2^q)
    (D P : Scatter.Matrices n) (num : PairRep H scores dim D) (own : PairRep H owners dim P) :
    let out := pack H large space dim p scores owners labels c pad neg room
    let f := (MatrixStore.loadPrepared out.heap out.value space).value
    f=fields large dim p scores f.index owners.one labels c pad neg ∧
    f.index.val<out.heap.next ∧
    PairRep out.heap ⟨f.zero,f.one⟩ dim D ∧
    PairRep out.heap ⟨f.index,f.cache⟩ dim P := by
  let m := MatrixStore.copyMatrix H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  have hNext : m.heap.next=H.next+2*n+1 := copy_next H large owners.zero dim _
  let f := fields large dim p scores m.value owners.one labels c pad neg
  let s := StoredPreparation.store m.heap space f (show m.heap.next+1<2^q by omega)
  have ext := StoredPreparation.store_extension m.heap space f (show m.heap.next+1<2^q by omega)
  have old := MatrixStore.copy_matrix_extension H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  have outer := MatrixStore.copy_matrix_rep H large owners.zero dim (show H.next+2*n+1<2^q by omega) P.zero own.zero
  have spec := MatrixStore.load_prepared_exact s.heap s.value space f
    (StoredPreparation.store_node m.heap space f (show m.heap.next+1<2^q by omega))
  change let g := (MatrixStore.loadPrepared s.heap s.value space).value
    g=fields large dim p scores g.index owners.one labels c pad neg ∧
    g.index.val<s.heap.next ∧ PairRep s.heap ⟨g.zero,g.one⟩ dim D ∧ PairRep s.heap ⟨g.index,g.cache⟩ dim P
  rw [spec]
  have frame := extension_trans old ext
  exact ⟨rfl,Nat.lt_of_lt_of_le outer.live ext.next,
    ⟨matrix_rep_extension frame _ _ _ num.zero,matrix_rep_extension frame _ _ _ num.one⟩,
    ⟨matrix_rep_extension ext _ _ _ outer,matrix_rep_extension frame _ _ _ own.one⟩⟩

/-- Constant-size readout, charged separately from the builder and from cell reads. -/
def readEndpoints {q n : Nat} (H : Heap q) (p : Word q) (space : 14<2^q)
    (_dim : Dimension q n) : BitWork (Option (Fin n) × Option (Fin n)) :=
  let f := MatrixStore.loadPrepared H p space
  ⟨(checkedIndex n f.value.start.val,checkedIndex n f.value.finish.val),f.bitOperations+12*fee q⟩

theorem endpoint_read_cost {q n : Nat} (H : Heap q) (p : Word q) (space : 14<2^q) (dim : Dimension q n) :
    (readEndpoints H p space dim).bitOperations=56*fee q := by
  simp only [readEndpoints,MatrixStore.load_prepared_cost]
  omega

/-- Read a represented cell through the actual row, score and Code references. -/
def readZeroEdge {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (ref : Word q) (dim : Dimension q n) (i j : Fin n) : BitWork (Option (Witness.Node n (ZeroKey n))) :=
  let f := MatrixStore.loadPrepared H ref space
  let x := ProvenancePass.readLeaf H large ⟨f.value.zero,f.value.one⟩ ⟨f.value.index,f.value.cache⟩ dim false i j
  ⟨x.value.map (fun (_,e,w) => ⟨i,j,0,w,.edge e⟩),f.bitOperations+x.bitOperations+16*fee q⟩

theorem zero_read_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (ref : Word q) (dim : Dimension q n) (i j : Fin n) :
    (readZeroEdge H large space ref dim i j).bitOperations≤108*fee q := by
  let f := MatrixStore.loadPrepared H ref space
  have h := ProvenancePass.read_leaf_cost H large ⟨f.value.zero,f.value.one⟩ ⟨f.value.index,f.value.cache⟩ dim false i j
  dsimp only [readZeroEdge]
  rw [MatrixStore.load_prepared_cost]
  dsimp only [f] at h
  omega
end Ohlc.WitnessConstruction

