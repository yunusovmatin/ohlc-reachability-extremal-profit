import WitnessFinish.Query
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total Witness WitnessSchedule WitnessIntegration Arena
open TenStore (Ten get map sum componentAt signAt)
attribute [local irreducible] runOne ProvenancePass.complete WitnessIntegration.sourceOf

abbrev Arenas (q : Nat) := Ten (Action q (QueryPacket q))

/-- Finite arena identifiers have the original component/sign order. The
    ten heap fields are independent. Only the indicated heap may interpret
    a query address. -/
def runArenas (I : Instance) (b : Nat) (fit : InputFits I b) : Arenas (globalWidth I b) :=
  ⟨runOne I b fit .markedLive true false,runOne I b fit .markedNonloss true false,
   runOne I b fit .markedLoss true false,runOne I b fit .markedLive true true,
   runOne I b fit .markedNonloss true true,runOne I b fit .markedLoss true true,
   runOne I b fit .quotaNonloss true false,runOne I b fit .quotaLoss true false,
   runOne I b fit .quotaNonloss true true,runOne I b fit .quotaLoss true true⟩

theorem run_arenas_at (I : Instance) (b : Nat) (fit : InputFits I b) (k : Fin 10) :
    get (runArenas I b fit) k=runOne I b fit (componentAt k) true (signAt k) := by
  rcases k with ⟨k,h⟩
  have hc : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem hit_root_cast {q n m : Nat} (eq : n=m) (xs : Option (Hit q)) :
    cast (congrArg (fun k => Option (Root k)) eq) (xs.bind (Hit.root n))=xs.bind (Hit.root m) := by
  subst m
  rfl

theorem query_terminal_cast {n m : Nat} (eq : n=m) (x : Query n) :
    (cast (congrArg Query eq) x).terminal=cast (congrArg (fun k => Option (Root k)) eq) x.terminal := by
  subst m
  rfl

def terminalAt {q : Nat} (a : Arenas q) (i : Fin 10) : Option (Hit q) :=
  (get a i).value.terminal

theorem one_terminal_eq (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (runOne I b fit c pad neg).value.terminal.bind (Hit.root (Bridge.vertices I).length)=
      (runQuery I b fit c pad neg (budget I.params c)).terminal := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let xs := (runOne I b fit c pad neg).value.terminal
  have eq : xs.bind (Hit.root r.size)=(runCore d (budget I.params c)).terminal :=
    (actual_one_root I b fit c pad neg).selected.exactRoot
  change xs.bind _=(cast (congrArg Query r.canonical) (runCore d (budget I.params c))).terminal
  rw [query_terminal_cast r.canonical,←eq,hit_root_cast r.canonical xs]

theorem all_terminal_eq (I : Instance) (b : Nat) (fit : InputFits I b) (k : Fin 10) :
    (terminalAt (runArenas I b fit) k).bind (Hit.root (Bridge.vertices I).length)=
      (get (WitnessIntegration.tenQueries I b fit) k).terminal := by
  rw [terminalAt,run_arenas_at,WitnessIntegration.ten_queries_at]
  exact one_terminal_eq I b fit _ true _

theorem terminal_is_encoded (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (h : Hit (globalWidth I b)) (found : (runOne I b fit c pad neg).value.terminal=some h) :
    ∃ r : Root (Bridge.vertices I).length, h.root (Bridge.vertices I).length=some r ∧
      decodeWire h.score=.finite r.gain ∧ h.count.val=budget I.params c ∧ h.address.val<(runOne I b fit c pad neg).heap.next := by
  let old := ProvenancePass.complete I b fit c pad neg
  obtain ⟨i,j,r,node,ds,df,hr,lk,rep,live,si,sj,nc,cnt,gain,score⟩ :=
    (actual_one_root I b fit c pad neg).selected.live h found
  have shift {q n m : Nat} (e : n=m) (h : Hit q) (r : Root n)
      (hr : h.root n=some r) (score : decodeWire h.score=.finite r.gain) :
      ∃r' : Root m, h.root m=some r' ∧ decodeWire h.score=.finite r'.gain := by
    subst m
    exact ⟨r,hr,score⟩
  obtain ⟨r',er,es⟩ := shift old.canonical h r hr score
  exact ⟨r',er,es,cnt,live⟩

theorem ten_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
    sum (map Action.bitOperations (runArenas I b fit))≤2030000000000000000*budgetFactor I b := by
  have all (k : Fin 10) :
      get (map Action.bitOperations (runArenas I b fit)) k≤203000000000000000*budgetFactor I b := by
    rw [TenStore.get_map,run_arenas_at]
    exact (actual_one_root I b fit _ true _).cost
  have h := TenStore.sum_bound _ _ all
  rw [←Nat.mul_assoc,show 10*203000000000000000=2030000000000000000 by decide] at h
  exact h

end Ohlc.WitnessFinish
