import WitnessFinish.Plan
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Witness MatrixStore
open TenStore (Ten get map)
attribute [local irreducible] TenStore.storeDirectory TenStore.storeResults StoredPreparation.store

def boundaryRefs {q : Nat} (a : Arenas q) : Ten (Word q) :=
  map (fun x => x.value.handles.zero.boundary) a

def outputFields {q : Nat} (large : 12<2^q) (dir score : Word q) (p : Plan q) : StoredPreparation.Fields q :=
  ⟨dir,score,choiceWord large p.markedLo,choiceWord large p.markedHi,
    choiceWord large p.quotaLo,choiceWord large p.quotaHi,
    zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q⟩

inductive Goal where
  | markedLo | markedHi | quotaLo | quotaHi
  deriving DecidableEq

def Goal.ids : Goal → List (Fin 10)
  | .markedLo => markedLow
  | .markedHi => markedHigh
  | .quotaLo => quotaLow
  | .quotaHi => quotaHigh

def Goal.word {q : Nat} : Goal → StoredPreparation.Fields q → Word q
  | .markedLo,f => f.zero
  | .markedHi,f => f.one
  | .quotaLo,f => f.labels
  | .quotaHi,f => f.start

def Goal.value (g : Goal) (r : Scatter.Results) : Weight :=
  match g with
  | .markedLo => r.markedLo
  | .markedHi => r.markedHi
  | .quotaLo => r.quotaLo
  | .quotaHi => r.quotaHi

structure OutputRefs (q : Nat) where
  root : Word q
  values : Scatter.Results

def newDirectory {q : Nat} (space : 22<2^q) (a : Arenas q) : Action q (Word q) :=
  TenStore.storeDirectory (emptyHeap q) space (boundaryRefs a) (by change 2<2^q; omega)

theorem new_directory_next {q : Nat} (space : 22<2^q) (a : Arenas q) :
    (newDirectory space a).heap.next=2 := TenStore.directory_next _ _ _ _

/-- The only additional arena contains the directory, four signed-to-physical
    output values and the four winning arena identifiers. -/
def packOutput {q : Nat} (space : 22<2^q) (a : Arenas q)
    (safe : TenStore.ResultFits q (planValues (plan a).value)) : Action q (OutputRefs q) :=
  let p := plan a
  let d := newDirectory space a
  let large : 12<2^q := by omega
  let s := TenStore.storeResults d.heap large (planValues p.value) safe
    (by rw [new_directory_next]; omega)
  let f := outputFields large d.value s.value p.value
  let r := StoredPreparation.store s.heap (by omega) f
    (by rw [TenStore.store_results_next,new_directory_next]; omega)
  let vals := TenStore.readResults r.heap large s.value
  ⟨⟨r.value,vals.value⟩,r.heap,p.bitOperations+d.bitOperations+s.bitOperations+r.bitOperations+vals.bitOperations+128*fee q⟩

theorem directory_frame {q : Nat} {H J : Heap q} (ext : Extension H J) (space : 22<2^q)
    (ref : Word q) (refs : Ten (Word q)) (rep : TenStore.DirectoryRep H space ref refs) :
    TenStore.DirectoryRep J space ref refs := by
  refine ⟨Nat.lt_of_lt_of_le rep.live ext.next,?_,?_,?_⟩
  · rw [ext.frame ref rep.live]; exact rep.tag
  · rw [ext.frame ref rep.live]; exact rep.length
  · intro i; rw [ext.frame ref rep.live]; exact rep.contents i

theorem values_frame {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ref : Word q) (values : Scatter.Results) (rep : TenStore.ResultsRep H large ref values) :
    TenStore.ResultsRep J large ref values := by
  obtain ⟨p,r,value⟩ := rep
  refine ⟨p,⟨Nat.lt_of_lt_of_le r.live ext.next,?_,?_,?_⟩,value⟩
  · rw [ext.frame ref r.live]; exact r.tag
  · rw [ext.frame ref r.live]; exact r.length
  · intro i; rw [ext.frame ref r.live]; exact r.contents i

structure PackOK {q : Nat} (space : 22<2^q) (a : Arenas q) (o : Action q (OutputRefs q)) : Prop where
  facts : ∃ (dir score : Word q),
    StoredPreparation.Node o.heap o.value.root (by omega) (outputFields (by omega) dir score (plan a).value) ∧
    TenStore.DirectoryRep o.heap space dir (boundaryRefs a) ∧
    TenStore.ResultsRep o.heap (by omega) score (planValues (plan a).value)
  value : o.value.values=planValues (plan a).value
  next : o.heap.next=4
  words : o.heap.allocatedWords=47
  cost : o.bitOperations≤1800*fee q

theorem pack_output_spec {q : Nat} (space : 22<2^q) (a : Arenas q)
    (safe : TenStore.ResultFits q (planValues (plan a).value)) : PackOK space a (packOutput space a safe) := by
  let p := plan a
  let d := newDirectory space a
  have large : 12<2^q := by omega
  have r0 : d.heap.next+1<2^q := by rw [new_directory_next]; omega
  let s := TenStore.storeResults d.heap large (planValues p.value) safe r0
  let f := outputFields large d.value s.value p.value
  have r1 : s.heap.next+1<2^q := by rw [TenStore.store_results_next,new_directory_next]; omega
  let r := StoredPreparation.store s.heap (by omega) f r1
  have sExt : Extension d.heap s.heap := TenStore.store_results_extension _ _ _ _ _
  have rExt : Extension s.heap r.heap := StoredPreparation.store_extension _ _ _ _
  have dRep : TenStore.DirectoryRep d.heap space d.value (boundaryRefs a) := TenStore.directory_rep _ _ _ _
  have sRep : TenStore.ResultsRep s.heap large s.value (planValues p.value) := TenStore.store_results_rep _ _ _ _ _
  have rRep : StoredPreparation.Node r.heap r.value (by omega) f := StoredPreparation.store_node _ _ _ _
  have dFinal := directory_frame (extension_trans sExt rExt) space _ _ dRep
  have sFinal := values_frame rExt large _ _ sRep
  dsimp only [packOutput]
  refine ⟨⟨d.value,s.value,rRep,dFinal,sFinal⟩,TenStore.read_results_value _ _ _ _ sFinal,?_,?_,?_⟩
  · change r.heap.next=4
    rw [StoredPreparation.store_next,TenStore.store_results_next,new_directory_next]
  · change r.heap.allocatedWords=47
    rw [StoredPreparation.store_words,TenStore.store_results_words]
    have dWords : d.heap.allocatedWords=22 := TenStore.directory_words _ _ _ _
    rw [dWords]
  · change p.bitOperations+d.bitOperations+s.bitOperations+r.bitOperations+
      (TenStore.readResults r.heap large s.value).bitOperations+128*fee q≤_
    have pCost := plan_cost a
    have dCost : d.bitOperations≤512*fee q := TenStore.directory_cost _ _ _ _
    have sCost : s.bitOperations≤256*fee q := TenStore.store_results_cost _ _ _ _ _
    have rCost : r.bitOperations≤53*fee q := StoredPreparation.store_cost _ _ _ _
    rw [TenStore.read_results_cost]
    change p.bitOperations≤676*fee q at pCost
    omega

end Ohlc.WitnessFinish
