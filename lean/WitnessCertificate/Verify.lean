import WitnessCertificate.QueryCheck
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical PowerStore

def scoreAt (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) : Weight :=
  (actualNumerical I b fit (TenStore.componentAt id) (TenStore.signAt id)).value

def gatherScores (I : Instance) (b : Nat) (fit : InputFits I b) :
    List (Fin 10) → List (QueryImage (globalWidth I b+1)) → Option (List Weight)
  | [],[] => some []
  | i::is,a::as =>
    let raw := scoreAt I b fit i
    if queryCheck I (widened_large (global_large I b)) i a raw then
      (gatherScores I b fit is as).map (raw::·)
    else none
  | _,_ => none

def getScore (scores : List Weight) (id : Fin 10) : Weight :=
  scores[id.val]?.getD .infinity

def groupCheck {w : Nat} (large : 12<2^w) (raw : Fin 10 → Weight) (ids : List (Fin 10))
    (winner : Word w) (claim : Wire w) : Bool :=
  match select raw ids with
  | none => decide (winner.val=10 ∧ parseWeight large claim=some .infinity)
  | some (id,z) => decide (winner.val=id.val ∧ parseWeight large claim=some (.finite (Bridge.sign (TenStore.signAt id) z)))

def checkOutput {w : Nat} (large : 12<2^w) (raw : Fin 10 → Weight) (out : OutputPacket w) : Bool :=
  groupCheck large raw markedLow out.markedLoId out.results.markedLo &&
  groupCheck large raw markedHigh out.markedHiId out.results.markedHi &&
  groupCheck large raw quotaLow out.quotaLoId out.results.quotaLo &&
  groupCheck large raw quotaHigh out.quotaHiId out.results.quotaHi &&
  decide (out.results.empty.val=(if (select raw quotaLow).isNone then 1 else 0))

/-- Executable bitstream verifier. The cost of this executable (including
    decoding and typed graph/list operations) has not been formalised. -/
def verify (I : Instance) (b : Nat) (fit : InputFits I b) (bs : List Bool) : Bool :=
  let large := widened_large (global_large I b)
  match parse large bs with
  | none => false
  | some image =>
    match gatherScores I b fit (List.finRange 10) image.queries with
    | none => false
    | some scores => checkOutput large (getScore scores) image.output

theorem gather_scores_exact (I : Instance) (b : Nat) (fit : InputFits I b) (ids : List (Fin 10))
    (qs : List (QueryImage (globalWidth I b+1))) (rs : List Weight)
    (ok : gatherScores I b fit ids qs=some rs) :
    rs=ids.map (scoreAt I b fit) ∧
    qs.length=ids.length ∧
    ∀ k (ki : k<ids.length) (kq : k<qs.length),
      independentlyCheck I b fit ids[k] qs[k]=true := by
  induction ids generalizing qs rs with
  | nil =>
    cases qs with
    | nil => simp [gatherScores] at ok; subst rs; simp
    | cons a as => simp [gatherScores] at ok
  | cons id ids ih =>
    cases qs with
    | nil => simp [gatherScores] at ok
    | cons a as =>
      by_cases pass : queryCheck I (widened_large (global_large I b)) id a (scoreAt I b fit id)=true
      · cases tail : gatherScores I b fit ids as with
        | none => simp [gatherScores,pass,tail] at ok
        | some r =>
          have eq : scoreAt I b fit id::r=rs := by
            simpa only [gatherScores,pass,if_true,tail,Option.map_some,Option.some.injEq] using ok
          obtain ⟨hr,hq,hall⟩ := ih as r tail
          refine ⟨eq.symm.trans (by simp [hr]),by simp [hq],?_⟩
          intro k ki kq
          cases k with
          | zero => exact pass
          | succ k => exact hall k (by simpa using ki) (by simpa using kq)
      · simp [gatherScores,pass] at ok

theorem checked_scores_actual (I : Instance) (b : Nat) (fit : InputFits I b)
    (qs : List (QueryImage (globalWidth I b+1))) (rs : List Weight)
    (ok : gatherScores I b fit (List.finRange 10) qs=some rs) (id : Fin 10) :
    getScore rs id=componentRaw I (TenStore.componentAt id) (TenStore.signAt id) := by
  rw [(gather_scores_exact I b fit _ qs rs ok).1]
  unfold getScore
  rw [List.getElem?_eq_getElem (by simp only [List.length_map,List.length_finRange]; exact id.isLt),
    List.getElem_map,List.getElem_finRange]
  exact independent_score I b fit id

theorem verify_checked (I : Instance) (b : Nat) (fit : InputFits I b) (bs : List Bool)
    (ok : verify I b fit bs=true) :
    ∃ img, parse (widened_large (global_large I b)) bs=some img ∧
      img.queries.length=10 ∧
      (∀ k : Fin 10, ∀ hk : k.val<img.queries.length,
        independentlyCheck I b fit k img.queries[k.val]=true) ∧
      checkOutput (widened_large (global_large I b))
        (fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id)) img.output=true := by
  unfold verify at ok
  dsimp only at ok
  cases e : parse (widened_large (global_large I b)) bs with
  | none => simp [e] at ok
  | some img =>
    cases f : gatherScores I b fit (List.finRange 10) img.queries with
    | none => simp [e,f] at ok
    | some rs =>
      simp only [e,f] at ok
      obtain ⟨_,len,each⟩ := gather_scores_exact I b fit _ img.queries rs f
      refine ⟨img,rfl,by simpa using len,?_,?_⟩
      · intro k hk
        have h := each k.val (by simp only [List.length_finRange]; exact k.isLt) hk
        simpa only [List.getElem_finRange] using h
      · have scores := funext (checked_scores_actual I b fit img.queries rs f)
        rwa [scores] at ok

end Ohlc.WitnessCertificate

