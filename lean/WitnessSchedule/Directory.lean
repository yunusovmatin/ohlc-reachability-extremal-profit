import WitnessSchedule.Unit
import PowerStore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit Arena WitnessIntegration WitnessConstruction MatrixStore

structure RootWords (q : Nat) where
  score : Word q
  stage : Option (Word q)
  count : Word q

structure Directory (q : Nat) where
  head : Word q
  length : Word q

structure Current (q : Nat) where
  dir : Directory q
  root : RootWords q

def child {q : Nat} (present value : Word q) : Option (Word q) :=
  if present.val=1 then some value else none

theorem child_flag {q : Nat} (large : 12<2^q) (x : Option (Word q)) :
    child (StoredPreparation.flagWord large x.isSome) (x.getD (zeroWord q))=x := by
  cases x <;> simp [child,StoredPreparation.flagWord]

/-- Read one layer cell via its record and immutable score/payload handles. -/
def readLayer {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (Option (Witness.Node n (Ref n))) :=
  let f := loadPrepared H p space
  let result :=
    if f.value.component.val=1 then readUnit H large space p dim i j
    else if f.value.component.val=2 then
      ⟨if i=j then some ⟨i,j,0,0,.empty⟩ else none,12*fee q⟩
    else readJoin H f.value.zero f.value.one (child f.value.index f.value.start)
      (child f.value.cache f.value.finish) f.value.count dim i j
  ⟨result.value,f.bitOperations+result.bitOperations+12*fee q⟩

theorem read_layer_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (readLayer H large space p dim i j).bitOperations≤164*fee q := by
  dsimp only [readLayer]
  rw [load_prepared_cost]
  split
  · have h := read_unit_cost H large space p dim i j
    omega
  · split
    · dsimp only
      omega
    · rw [read_join_cost]
      omega

def RootRep {q n : Nat} (H : Heap q) (dim : Dimension q n) (w : RootWords q) (r : Roots n) : Prop :=
  MatrixRep H w.score dim r.matrix ∧ RootFamily (w.stage.map Fin.val) r ∧ w.count.val=r.count

theorem root_rep_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (dim : Dimension q n) (w : RootWords q) (r : Roots n) (rep : RootRep H dim w r) :
    RootRep J dim w r :=
  ⟨matrix_rep_extension ext w.score dim r.matrix rep.1,rep.2.1,rep.2.2⟩

/-- Store-backed layer cells are stable under subsequent immutable allocations. -/
def LayerRep {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (p : Word q)
    (dim : Dimension q n) (L : Layer n) : Prop :=
  ∀ {J : Heap q}, Extension H J → ∀ i j : Fin n, (readLayer J large space p dim i j).value=L[i][j]

inductive Chain {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n) :
    Word q → List (Layer n) → Prop
  | empty : Chain H large space dim (zeroWord q) []
  | push {p prev : Word q} {ls : List (Layer n)} {L : Layer n} {f : StoredPreparation.Fields q} :
      StoredPreparation.Node H p space f → f.vertices=prev → f.labels.val=ls.length →
      LayerRep H large space p dim L → Chain H large space dim prev ls →
      Chain H large space dim p (ls++[L])

theorem node_frame {q : Nat} {H J : Heap q} (ext : Extension H J)
    (p : Word q) (space : 14<2^q) (f : StoredPreparation.Fields q)
    (node : StoredPreparation.Node H p space f) : StoredPreparation.Node J p space f := by
  refine ⟨Nat.lt_of_lt_of_le node.live ext.next,?_,?_,?_⟩
  · rw [ext.frame p node.live]
    exact node.tag
  · rw [ext.frame p node.live]
    exact node.length
  · intro i
    rw [ext.frame p node.live]
    exact node.contents i

theorem chain_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    {large : 12<2^q} {space : 14<2^q} {dim : Dimension q n} {p : Word q} {ls : List (Layer n)}
    (chain : Chain H large space dim p ls) : Chain J large space dim p ls := by
  induction chain with
  | empty => exact .empty
  | push node prev stage layer old ih =>
    exact .push (node_frame ext _ space _ node) prev stage
      (fun future i j => layer (extension_trans ext future) i j) ih

/-- Every chronological layer has a live descriptor with exactly its cells. -/
theorem chain_record {q n : Nat} {H : Heap q} {large : 12<2^q} {space : 14<2^q}
    {dim : Dimension q n} {p : Word q} {ls : List (Layer n)}
    (chain : Chain H large space dim p ls) (k : Nat) (L : Layer n) (atStage : ls[k]?=some L) :
    ∃ (ptr : Word q) (f : StoredPreparation.Fields q), StoredPreparation.Node H ptr space f ∧
      f.labels.val=k ∧ LayerRep H large space ptr dim L := by
  induction chain with
  | empty => simp at atStage
  | @push p prev ls layer f node back label cells old ih =>
    rw [List.getElem?_append] at atStage
    split at atStage
    · exact ih atStage
    · have hit : k-ls.length=0 := by
        by_cases h : k-ls.length=0
        · exact h
        · have miss : ([layer] : List (Layer n))[k-ls.length]?=none :=
            List.getElem?_eq_none (by simp; omega)
          rw [miss] at atStage
          cases atStage
      have same : k=ls.length := by omega
      rw [hit] at atStage
      cases atStage
      exact ⟨p,f,node,label.trans same.symm,cells⟩

structure DirRep {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (dim : Dimension q n) (d : Directory q) (p : Pool n) : Prop where
  chain : Chain H large space dim d.head p.layers
  length : d.length.val=p.layers.length
  small : d.length.val≤H.next

/-- Retains every old layer and the cached ordinal under a heap extension. -/
theorem dir_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    {large : 12<2^q} {space : 14<2^q} {dim : Dimension q n} {d : Directory q} {p : Pool n}
    (rep : DirRep H large space dim d p) : DirRep J large space dim d p :=
  ⟨chain_frame ext rep.chain,rep.length,Nat.le_trans rep.small ext.next⟩

def appendRecord {q : Nat} (H : Heap q) (space : 14<2^q) (dir : Directory q)
    (f : StoredPreparation.Fields q) (room : H.next+1<2^q) (len : dir.length.val≤H.next) :
    Action q (Current q) :=
  let store := StoredPreparation.store H space f room
  ⟨⟨⟨store.value,⟨dir.length.val+1,by omega⟩⟩,⟨f.zero,some dir.length,f.count⟩⟩,
    store.heap,store.bitOperations+24*fee q⟩

theorem append_root {q : Nat} (H : Heap q) (space : 14<2^q) (dir : Directory q)
    (f : StoredPreparation.Fields q) (room : H.next+1<2^q) (len : dir.length.val≤H.next) :
    (appendRecord H space dir f room len).value.root=⟨f.zero,some dir.length,f.count⟩ := rfl

theorem append_facts {q : Nat} (H : Heap q) (space : 14<2^q) (dir : Directory q)
    (f : StoredPreparation.Fields q) (room : H.next+1<2^q) (len : dir.length.val≤H.next) :
    let out := appendRecord H space dir f room len
    StoredPreparation.Node out.heap out.value.dir.head space f ∧ Extension H out.heap ∧
    out.heap.next=H.next+1 ∧ out.heap.allocatedWords=H.allocatedWords+14 ∧ out.bitOperations≤77*fee q := by
  have cost := StoredPreparation.store_cost H space f room
  dsimp only [appendRecord]
  exact ⟨StoredPreparation.store_node H space f room,StoredPreparation.store_extension H space f room,
    StoredPreparation.store_next H space f room,StoredPreparation.store_words H space f room,by omega⟩

theorem append_dir {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (dir : Directory q) (p : Pool n) (rep : DirRep H large space dim dir p)
    (f : StoredPreparation.Fields q) (room : H.next+1<2^q)
    (parent : f.vertices=dir.head) (stage : f.labels=dir.length) (L : Layer n)
    (layer : let out := appendRecord H space dir f room rep.small
             LayerRep out.heap large space out.value.dir.head dim L) :
    let out := appendRecord H space dir f room rep.small
    DirRep out.heap large space dim out.value.dir (p.extend L) := by
  have h := append_facts H space dir f room rep.small
  have key : f.labels.val=p.layers.length := (congrArg Fin.val stage).trans rep.length
  refine ⟨.push h.1 parent key layer (chain_frame h.2.1 rep.chain),?_,?_⟩
  · simp [appendRecord,Pool.extend,rep.length]
  · change dir.length.val+1≤(appendRecord H space dir f room rep.small).heap.next
    rw [h.2.2.1]
    exact Nat.add_le_add_right rep.small 1

end Ohlc.WitnessSchedule

