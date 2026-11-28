import WitnessFinish.Choices
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Witness
open TenStore (get)

structure Plan (q : Nat) where
  markedLo : Option (Choice q)
  markedHi : Option (Choice q)
  quotaLo : Option (Choice q)
  quotaHi : Option (Choice q)

def plan {q : Nat} (a : Arenas q) : BitWork (Plan q) :=
  let ml := selectHits (terminalAt a) markedLow
  let mh := selectHits (terminalAt a) markedHigh
  let ql := selectHits (terminalAt a) quotaLow
  let qh := selectHits (terminalAt a) quotaHigh
  ⟨⟨ml.value,mh.value,ql.value,qh.value⟩,ml.bitOperations+mh.bitOperations+ql.bitOperations+qh.bitOperations+20*fee q⟩

theorem plan_cost {q : Nat} (a : Arenas q) : (plan a).bitOperations≤676*fee q := by
  dsimp only [plan]
  rw [select_hits_cost,select_hits_cost,select_hits_cost,select_hits_cost]
  change (196*fee q+196*fee q+132*fee q+132*fee q+20*fee q)≤676*fee q
  omega

def planValues {q : Nat} (p : Plan q) : Scatter.Results :=
  let ml := choiceValue p.markedLo
  let mh := choiceValue p.markedHi
  let ql := choiceValue p.quotaLo
  let qh := choiceValue p.quotaHi
  ⟨ml,mh,ql,qh,decide (ql=.infinity)⟩

theorem plan_values (I : Instance) (b : Nat) (fit : InputFits I b) :
    planValues (plan (runArenas I b fit)).value=(WitnessIntegration.buildWitnesses I b fit).values := by
  have m := (choice_exact I b fit markedLow).2
  have M := (choice_exact I b fit markedHigh).2
  have q := (choice_exact I b fit quotaLow).2
  have Q := (choice_exact I b fit quotaHigh).2
  dsimp only [planValues,plan,WitnessIntegration.buildWitnesses]
  rw [m,M,q,Q]

theorem values_fit (I : Instance) (b : Nat) (fit : InputFits I b) :
    TenStore.ResultFits (globalWidth I b) (planValues (plan (runArenas I b fit)).value) := by
  have h := TenStore.aggregate_fits (TenStore.expected I) (TenStore.run_ten_fits I b fit)
  rw [TenStore.aggregate_value,TenStore.assembled_expected] at h
  rw [plan_values,WitnessIntegration.constructed_values,TenStore.evaluate_value]
  exact h

/-- The sentinel 10 denotes absence. Finite winners reuse the terminal hit
    in their arena. Their signed gain and DAG coordinates are never copied
    into a second DAG. -/
def choiceWord {q : Nat} (large : 12<2^q) (p : Option (Choice q)) : Word q :=
  match p with
  | none => ⟨10,by omega⟩
  | some c => ⟨c.1.val,by have h:=c.1.isLt; omega⟩

def followChoice {q : Nat} (a : Arenas q) (w : Word q) : Option (Choice q) :=
  if h : w.val<10 then (terminalAt a ⟨w.val,h⟩).map (fun hit => (⟨w.val,h⟩,hit)) else none

theorem follow_choice_exact {q : Nat} (large : 12<2^q) (a : Arenas q) (ids : List (Fin 10)) :
    let p := (selectHits (terminalAt a) ids).value
    followChoice a (choiceWord large p)=p := by
  dsimp only
  cases h : (selectHits (terminalAt a) ids).value with
  | none => rfl
  | some p =>
    have eq := (select_hits_origin (terminalAt a) ids p h).2
    dsimp only [choiceWord,followChoice]
    rw [dif_pos p.1.isLt]
    change (terminalAt a p.1).map _=some p
    rw [eq]
    cases p
    rfl

end Ohlc.WitnessFinish
