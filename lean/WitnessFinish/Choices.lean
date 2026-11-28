import WitnessFinish.Ten
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Witness
open TenStore (get signAt)

abbrev Choice (q : Nat) := Fin 10 × Hit q

def hitWeight {q : Nat} : Option (Hit q) → Weight
  | none => .infinity
  | some h => decodeWire h.score

def chooseHit {q : Nat} : Option (Choice q) → Option (Choice q) → Option (Choice q)
  | none,b => b
  | a,none => a
  | some a,some b =>
    match decodeWire a.2.score,decodeWire b.2.score with
    | .finite x,.finite y => if x≤y then some a else some b
    | .infinity,_ => some b
    | _,.infinity => some a

/-- Compare the signed scores. A tie keeps the earlier component. -/
def selectHits {q : Nat} (getHit : Fin 10 → Option (Hit q)) : List (Fin 10) → BitWork (Option (Choice q))
  | [] => ⟨none,4*fee q⟩
  | i::is =>
    let rest := selectHits getHit is
    let a := (getHit i).map (fun h => (i,h))
    ⟨chooseHit a rest.value,rest.bitOperations+64*fee q⟩

theorem select_hits_cost {q : Nat} (getHit : Fin 10 → Option (Hit q)) (ids : List (Fin 10)) :
    (selectHits getHit ids).bitOperations=(64*ids.length+4)*fee q := by
  induction ids with
  | nil => simp [selectHits]
  | cons i rest ih =>
    dsimp only [selectHits,List.length_cons]
    rw [ih]
    simp only [Nat.mul_succ,Nat.add_mul]
    omega

def choiceMeta {q : Nat} (a : Option (Choice q)) : Option (Fin 10×Int) :=
  a.bind (fun p => liftPick p.1 (decodeWire p.2.score))

theorem choice_step {q : Nat} (a b : Option (Choice q)) :
    choiceMeta (chooseHit a b)=choosePick (choiceMeta a) (choiceMeta b) := by
  cases a with
  | none => simp [chooseHit,choiceMeta,choosePick]
  | some a =>
    cases b with
    | none => cases ea : decodeWire a.2.score <;> simp [chooseHit,choiceMeta,liftPick,choosePick,ea]
    | some b =>
      cases ea : decodeWire a.2.score <;> cases eb : decodeWire b.2.score <;>
        simp [chooseHit,ea,eb,choiceMeta,liftPick,choosePick]
      split <;> simp_all [choiceMeta,liftPick]

theorem select_hits_meta {q : Nat} (getHit : Fin 10 → Option (Hit q)) (ids : List (Fin 10)) :
    choiceMeta (selectHits getHit ids).value=Witness.select (fun i => hitWeight (getHit i)) ids := by
  induction ids with
  | nil => rfl
  | cons i rest ih =>
    simp only [selectHits,choice_step,ih,Witness.select]
    cases h : getHit i <;> rfl

theorem choose_hit_origin {q : Nat} (a b : Option (Choice q)) (p : Choice q)
    (h : chooseHit a b=some p) : a=some p ∨ b=some p := by
  cases a with
  | none => exact Or.inr (by simpa [chooseHit] using h)
  | some a =>
    cases b with
    | none => exact Or.inl h
    | some b =>
      cases ea : decodeWire a.2.score <;> cases eb : decodeWire b.2.score <;> simp only [chooseHit,ea,eb] at h
      all_goals first | exact Or.inl h | exact Or.inr h | (split at h <;> first | exact Or.inl h | exact Or.inr h)

theorem select_hits_origin {q : Nat} (getHit : Fin 10 → Option (Hit q)) (ids : List (Fin 10)) (p : Choice q)
    (h : (selectHits getHit ids).value=some p) : p.1∈ids ∧ getHit p.1=some p.2 := by
  induction ids with
  | nil => cases h
  | cons i rest ih =>
    have h' := choose_hit_origin ((getHit i).map (fun h => (i,h))) (selectHits getHit rest).value p h
    rcases h' with fst|snd
    · obtain ⟨hit,found,eq⟩ := Option.map_eq_some_iff.mp fst
      subst p
      exact ⟨List.mem_cons_self ..,found⟩
    · obtain ⟨mem,found⟩ := ih snd
      exact ⟨List.mem_cons_of_mem _ mem,found⟩

def choiceValue {q : Nat} : Option (Choice q) → Weight
  | none => .infinity
  | some (i,h) => if signAt i then negate (decodeWire h.score) else decodeWire h.score

def interpretedChoice {q n : Nat} (p : Option (Choice q)) : Option (Winner n) := do
  let (i,h) ← p
  let r ← h.root n
  return ⟨i,r.reference,r.gain,Bridge.sign (signAt i) r.gain⟩

theorem hit_weight_canonical (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    hitWeight (terminalAt (runArenas I b fit) i)=WitnessIntegration.cachedScalar (WitnessIntegration.tenQueries I b fit) i := by
  have eq := all_terminal_eq I b fit i
  unfold WitnessIntegration.cachedScalar
  rw [←eq]
  cases h : terminalAt (runArenas I b fit) i with
  | none => rfl
  | some x =>
    have actual := h
    rw [terminalAt,run_arenas_at] at actual
    obtain ⟨r,root,score,_,_⟩ := terminal_is_encoded I b fit _ true _ x actual
    change decodeWire x.score=rootWeight (x.root _)
    rw [root,score]
    rfl

theorem choice_exact (I : Instance) (b : Nat) (fit : InputFits I b) (ids : List (Fin 10)) :
    let out := (selectHits (terminalAt (runArenas I b fit)) ids).value
    interpretedChoice (n:=(Bridge.vertices I).length) out=
      WitnessIntegration.selectGroup (WitnessIntegration.tenQueries I b fit) ids ∧
    choiceValue out=winnerValue (WitnessIntegration.selectGroup (WitnessIntegration.tenQueries I b fit) ids) := by
  let a := terminalAt (runArenas I b fit)
  let p := (selectHits a ids).value
  have picked : choiceMeta p=Witness.select (WitnessIntegration.cachedScalar (WitnessIntegration.tenQueries I b fit)) ids := by
    change choiceMeta (selectHits a ids).value=_
    rw [select_hits_meta,show (fun i => hitWeight (a i))=
      WitnessIntegration.cachedScalar (WitnessIntegration.tenQueries I b fit) from funext (hit_weight_canonical I b fit)]
  change interpretedChoice p=_ ∧ choiceValue p=_
  cases found : p with
  | none =>
    have no : choiceMeta p=none := by rw [found]; rfl
    simp [WitnessIntegration.selectGroup,←picked,no,interpretedChoice,choiceValue,winnerValue]
  | some pair =>
    obtain ⟨_,source⟩ := select_hits_origin a ids pair found
    have h : terminalAt (runArenas I b fit) pair.1=some pair.2 := source
    rw [terminalAt,run_arenas_at] at h
    obtain ⟨r,root,score,_,_⟩ := terminal_is_encoded I b fit _ true _ pair.2 h
    have atQuery := (all_terminal_eq I b fit pair.1).symm
    change (TenStore.get (WitnessIntegration.tenQueries I b fit) pair.1).terminal=(a pair.1).bind _ at atQuery
    rw [source] at atQuery
    change _=pair.2.root _ at atQuery
    rw [root] at atQuery
    have pick : choiceMeta p=some (pair.1,r.gain) := by
      rw [found]
      simp [choiceMeta,score,liftPick]
    rw [WitnessIntegration.selectGroup,←picked,pick]
    dsimp only
    rw [atQuery]
    constructor
    · simp [interpretedChoice,root]
    · cases neg : signAt pair.1 <;> simp [choiceValue,score,neg,negate,Bridge.sign,winnerValue]

end Ohlc.WitnessFinish
