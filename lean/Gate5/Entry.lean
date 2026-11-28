import Gate5.Report
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery

theorem score_space {w : Nat} (large : 12<2^w) : 22<2^(w+2) := by
  rw [Nat.pow_add]
  change 22<2^w*4
  omega

def dispatchQueries (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b+1) (x : External (globalWidth I b+1))
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    BitWork (Dispatch (w+2)) :=
  let start := initial (w+2) (score_space (same.symm ▸ widened_large (global_large I b)))
  let r := dispatch (queryCall I b fit w same x H d) 0 10 (by decide) start.value
  ⟨r,start.bitOperations+r.bitOperations⟩

def finishQueries {w : Nat} (large : 12<2^w) (d : Bank (parserWidth w) 166)
    (qs : BitWork (Dispatch (w+2))) : BitWork Bool :=
  let F := fee (parserWidth w)
  if qs.value.accepted then
    let out := readReport (q:=w+2) large d qs.value.scores
    ⟨out.value,qs.bitOperations+out.bitOperations+64*F⟩
  else ⟨false,qs.bitOperations+64*F⟩

def afterManifest (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (same : w=globalWidth I b+1) (x : External (globalWidth I b+1))
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    BitWork Bool :=
  let d' := cast (congrArg (fun k=>Bank (parserWidth k) 166) same.symm) d
  finishQueries (w:=w) (same.symm ▸ widened_large (global_large I b)) d'
    (dispatchQueries I b fit w same x H d)

/-- Only the physical supplied array and its descriptor cross the input
    boundary. Directory and score owners are separate. -/
def run (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : BitWork Bool :=
  let parsed := prefixManifest I b x
  let cfg := configuration I b
  let fixed := parsed.bitOperations+cfg.bitOperations+64*fee (parserWidth (cfg.value+1))
  match parsed.value with
  | none => ⟨false,fixed⟩
  | some (d,H) =>
    let r := afterManifest I b fit (cfg.value+1) (congrArg (·+1) (configuration_value I b)) x H d
    ⟨r.value,fixed+r.bitOperations⟩

attribute [local irreducible] dispatch queryCall prefixManifest checkedView guardedParse gatherScores readReport

theorem stored_dispatch (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (w : Nat) (same : w=globalWidth I b+1)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) :
    let r := (dispatchQueries I b fit w same x H d).value
    r.written≤10 ∧ r.visits≤10 ∧ r.scores.heap.next=2 ∧ r.scores.heap.allocatedWords=22 ∧
    (r.accepted=true →
      r.visits=10 ∧ r.written=10 ∧
      ∀ i : Fin 10, specSlot I b fit img len i=some (loadScore r.scores i).value) ∧
    (r.accepted=false →
      r.written<10 ∧ r.visits=r.written+1 ∧
      ∀ i : Fin 10, i.val=r.written → specSlot I b fit img len i=none) ∧
    (∀ i : Fin 10, i.val<r.written → specSlot I b fit img len i=some (loadScore r.scores i).value) ∧
    (dispatchQueries I b fit w same x H d).bitOperations≤
      r.visits*(2000000000000000000*(scale I b x)^9+58*fee (w+2))+81*fee (w+2) := by
  let C := queryCall I b fit w same x H d
  let A := initial (w+2) (score_space (same.symm ▸ widened_large (global_large I b)))
  let B := 2000000000000000000*(scale I b x)^9
  let r := dispatch C 0 10 (by decide) A.value
  have e := fun i=>query_call_handoff I b fit x H d w same v ok img len man parsed i
  have qe (i : Fin 10) : SlotResult C i=specSlot I b fit img len i := (e i).1
  have bounds (i : Fin 10) : (C i).bitOperations≤B := (e i).2.1
  have dc := dispatch_cost C B bounds 0 10 (by decide) A.value
  obtain ⟨a,live,cost⟩ := initial_contract (w+2) (score_space (same.symm ▸ widened_large (global_large I b)))
  obtain ⟨written,visits,yes,no,fields,_,_,stored,hist⟩ := dispatch_contract C 0 10 (by decide) A.value
  dsimp only [dispatchQueries]
  refine ⟨written,visits,stored.trans live,hist.trans a,?_,?_,?_,?_⟩
  · intro h
    obtain ⟨completed,seen⟩ := yes h
    refine ⟨seen,completed,fun i=> (qe i).symm.trans (fields i (by omega) ?_)⟩
    change r.written=10 at completed
    change i.val<0+r.written
    rw [completed]
    change i.val<10
    exact i.isLt
  · intro h
    obtain ⟨before,seen,first⟩ := no h
    exact ⟨before,seen,fun i eq=>(qe i).symm.trans (first i (by simpa only [Nat.zero_add] using eq))⟩
  · intro i h
    exact (qe i).symm.trans (fields i (by omega) (by simpa only [Nat.zero_add] using h))
  · change A.bitOperations+r.bitOperations≤r.visits*(B+58*fee (w+2))+81*fee (w+2)
    change r.bitOperations≤r.visits*(B+58*fee (w+2))+8*fee (w+2) at dc
    change A.bitOperations≤73*fee (w+2) at cost
    omega

theorem gather_if {I : Instance} {b : Nat} (fit : InputFits I b)
    (ids : List (Fin 10)) (qs : List (QueryImage (globalWidth I b+1)))
    (len : qs.length=ids.length)
    (all : ∀ (j : Nat) (a : j<ids.length) (c : j<qs.length),
      queryCheck I (widened_large (global_large I b)) ids[j] qs[j] (scoreAt I b fit ids[j])=true) :
    gatherScores I b fit ids qs=some (ids.map (scoreAt I b fit)) := by
  induction ids generalizing qs with
  | nil =>
    cases qs with
    | nil => rw [gatherScores];rfl
    | cons q qs => simp at len
  | cons i ids ih =>
    cases qs with
    | nil => simp at len
    | cons h hs =>
      have first := all 0 (by simp) (by simp)
      have ht : queryCheck I (widened_large (global_large I b)) i h (scoreAt I b fit i)=true := first
      have rest : gatherScores I b fit ids hs=some (ids.map (scoreAt I b fit)) :=
        ih hs (by simpa using len) (fun j a c=> all (j+1) (by simpa) (by simpa))
      rw [gatherScores,if_pos ht,rest]
      rfl

theorem protocol_slot_score (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    getScore ((List.finRange 10).map (scoreAt I b fit)) i=scoreAt I b fit i := by
  unfold getScore
  have h : i.val<((List.finRange 10).map (scoreAt I b fit)).length := by simpa using i.isLt
  rw [List.getElem?_eq_getElem h]
  simp only [Option.getD_some,List.getElem_map,List.getElem_finRange]
  rfl

theorem specSlot_some (I : Instance) (b : Nat) (fit : InputFits I b)
    (img : CertificateImage (globalWidth I b+1)) (len : img.queries.length=10)
    (i : Fin 10) (z : Weight) (eq : specSlot I b fit img len i=some z) :
    queryCheck I (widened_large (global_large I b)) i
      (img.queries[i.val]'(by rw [len];exact i.isLt)) (scoreAt I b fit i)=true ∧
    z=scoreAt I b fit i := by
  unfold specSlot at eq
  split at eq
  · rename_i pass
    exact ⟨pass,(Option.some.inj eq).symm⟩
  · contradiction

end Ohlc.Gate5
