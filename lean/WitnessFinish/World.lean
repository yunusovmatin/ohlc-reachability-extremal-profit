import WitnessFinish.Readout
import WitnessFinish.Memory
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total WitnessSchedule Witness
open TenStore (Ten get map sum componentAt signAt)
attribute [local irreducible] runArenas packOutput plan readWinner

def loadPlan {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (p : Word q) : BitWork (Plan q) :=
  let ml := readWinner H sp a p .markedLo
  let mh := readWinner H sp a p .markedHi
  let ql := readWinner H sp a p .quotaLo
  let qh := readWinner H sp a p .quotaHi
  ⟨⟨ml.value,mh.value,ql.value,qh.value⟩,ml.bitOperations+mh.bitOperations+ql.bitOperations+qh.bitOperations+20*fee q⟩

theorem load_plan_cost {q : Nat} (H : Heap q) (sp : 22<2^q) (a : Arenas q) (p : Word q) :
    (loadPlan H sp a p).bitOperations≤396*fee q := by
  have a0 := read_winner_cost H sp a p .markedLo
  have a1 := read_winner_cost H sp a p .markedHi
  have a2 := read_winner_cost H sp a p .quotaLo
  have a3 := read_winner_cost H sp a p .quotaHi
  dsimp only [loadPlan]
  omega

theorem load_plan_exact {q : Nat} (sp : 22<2^q) (a : Arenas q) (p : Action q (OutputRefs q))
    (ok : PackOK sp a p) : (loadPlan p.heap sp a p.value.root).value=(plan a).value := by
  obtain ⟨dir,score,node,dr,_⟩ := ok.facts
  have h (g : Goal) := read_winner_exact p.heap sp a p.value.root dir score g node dr
  dsimp only [loadPlan]
  rw [h .markedLo,h .markedHi,h .quotaLo,h .quotaHi]
  unfold plan
  rfl

structure World (q : Nat) where
  arenas : Arenas q
  output : Heap q
  ref : Word q
  winners : Plan q
  value : Scatter.Results
  bitOperations : Nat

def finishWorld {q : Nat} (sp : 22<2^q) (a : Arenas q) (safe : TenStore.ResultFits q (planValues (plan a).value))
    (layout : BitWork Nat) : World q :=
  let out := packOutput sp a safe
  let winners := loadPlan out.heap sp a out.value.root
  ⟨a,out.heap,out.value.root,winners.value,out.value.values,
    sum (map Action.bitOperations a)+out.bitOperations+winners.bitOperations+
      128*fee layout.value+4*layout.bitOperations⟩

/-- Ten query arenas plus a separate, constant-size output arena. -/
def construct (I : Instance) (b : Nat) (fit : InputFits I b) : World (globalWidth I b) :=
  finishWorld (TenStore.directorySpace I b) (runArenas I b fit) (values_fit I b fit) (layoutWork I b)

def Goal.pick {q : Nat} (g : Goal) (p : Plan q) : Option (Choice q) :=
  match g with
  | .markedLo => p.markedLo
  | .markedHi => p.markedHi
  | .quotaLo => p.quotaLo
  | .quotaHi => p.quotaHi

theorem pick_plan {q : Nat} (a : Arenas q) (g : Goal) :
    g.pick (plan a).value=(selectHits (terminalAt a) g.ids).value := by
  unfold plan
  cases g <;> rfl

structure WorldRep {q : Nat} (space : 22<2^q) (a : Arenas q) (out : World q) : Prop where
  arenas : out.arenas=a
  storage : ∃ (dir score : Word q),
    StoredPreparation.Node out.output out.ref (by omega) (outputFields (by omega) dir score (plan a).value) ∧
    TenStore.DirectoryRep out.output space dir (boundaryRefs a) ∧
    TenStore.ResultsRep out.output (by omega) score (planValues (plan a).value)
  winners : out.winners=(plan a).value
  value : out.value=planValues (plan a).value
  next : out.output.next=4
  words : out.output.allocatedWords=47

theorem world_rep {q : Nat} (sp : 22<2^q) (a : Arenas q)
    (safe : TenStore.ResultFits q (planValues (plan a).value)) (layout : BitWork Nat) :
    WorldRep sp a (finishWorld sp a safe layout) := by
  let p := packOutput sp a safe
  have h := pack_output_spec sp a safe
  exact ⟨rfl,h.facts,load_plan_exact sp a p h,h.value,h.next,h.words⟩

theorem world_cost {q : Nat} (sp : 22<2^q) (a : Arenas q)
    (safe : TenStore.ResultFits q (planValues (plan a).value)) (layout : BitWork Nat) (eq : layout.value=q) :
    (finishWorld sp a safe layout).bitOperations≤sum (map Action.bitOperations a)+2324*fee q+4*layout.bitOperations := by
  let p := packOutput sp a safe
  have c1 : p.bitOperations≤1800*fee q := (pack_output_spec sp a safe).cost
  have c2 := load_plan_cost p.heap sp a p.value.root
  change sum (map Action.bitOperations a)+p.bitOperations+(loadPlan p.heap sp a p.value.root).bitOperations+
    128*fee layout.value+4*layout.bitOperations≤_
  rw [eq]
  omega

theorem fee_factor (I : Instance) (b : Nat) : fee (globalWidth I b)≤16000000*budgetFactor I b := by
  have f := global_fee_linear I b
  have a : 1≤(N I+1)^6 := Nat.one_le_pow 6 (N I+1) (by omega)
  have k := PowerStore.quota_depth_positive I
  have x := Nat.mul_le_mul a k
  have f' := Nat.mul_le_mul_right ((combinedWidth I b)^2) x
  simp only [Nat.one_mul] at f'
  exact Nat.le_trans f (Nat.mul_le_mul_left _ f')

theorem construct_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
    (construct I b fit).bitOperations≤2031000000000000000*budgetFactor I b := by
  have h := world_cost (TenStore.directorySpace I b) (runArenas I b fit) (values_fit I b fit) (layoutWork I b)
    (layout_work_value I b)
  have t := ten_cost I b fit
  have f := fee_factor I b
  have layout := layout_factor_bound I b
  change (construct I b fit).bitOperations≤_ at h
  omega

end Ohlc.WitnessFinish
