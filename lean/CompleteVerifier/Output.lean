import CompleteVerifier.Root
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical

def pickWork (F : Nat) (scores : List Weight) : List (Fin 10) → BitWork (Option (Fin 10 × Int))
  | [] => ⟨none,8*F⟩
  | id::ids =>
    let head := listRead F scores id.val
    let tail := pickWork F scores ids
    ⟨choosePick (liftPick id (head.value.getD .infinity)) tail.value,
      head.bitOperations+tail.bitOperations+32*F⟩

theorem pick_work_value (F : Nat) (scores : List Weight) (ids : List (Fin 10)) :
    (pickWork F scores ids).value=select (getScore scores) ids := by
  induction ids with
  | nil => rfl
  | cons a as ih => simp only [pickWork,select,ih,list_read_value,getScore]

theorem pick_work_cost (F : Nat) (scores : List Weight) (small : scores.length≤10)
    (ids : List (Fin 10)) :
    (pickWork F scores ids).bitOperations≤(160*ids.length+8)*F := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    have scan := Nat.le_trans (list_read_cost F scores a.val)
      (Nat.mul_le_mul_right F (show 12*scores.length+8≤128 by omega))
    simp only [pickWork,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one] at ih ⊢
    omega

def weightBound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (x : Wire w) :
    Option Weight :=
  if x=infinityWire w then some .infinity else (gainBound large cap eq x).map Weight.finite

theorem weight_bound_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (x : Wire w) : weightBound large cap eq x=parseWeight large x := by
  simp only [weightBound,parseWeight,gain_bound_exact]

def reportGroup {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (picked : Option (Fin 10 × Int)) (winner : Word w) (claim : Wire w) : Bool :=
  match picked with
  | none => decide (winner.val=10 ∧ weightBound large cap eq claim=some .infinity)
  | some (id,z) =>
    decide (winner.val=id.val ∧ weightBound large cap eq claim=some (.finite (Bridge.sign (TenStore.signAt id) z)))

theorem report_group_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (scores : List Weight) (ids : List (Fin 10)) (winner : Word w) (claim : Wire w) :
    reportGroup large cap eq (select (getScore scores) ids) winner claim=
      groupCheck large (getScore scores) ids winner claim := by
  unfold reportGroup groupCheck
  cases select (getScore scores) ids <;> simp only [weight_bound_exact]

def outputWork {w : Nat} (large : 12<2^w) (scores : List Weight) (out : OutputPacket w) :
    BitWork Bool :=
  let F := fee (parserWidth w)
  let cap := doubleWork (parserWidth w) w 1 0
  let eq : cap.value=2^w := by rw [double_value,Nat.one_mul]
  let lo := pickWork F scores markedLow
  let hi := pickWork F scores markedHigh
  let qlo := pickWork F scores quotaLow
  let qhi := pickWork F scores quotaHigh
  let check := reportGroup large cap.value eq lo.value out.markedLoId out.results.markedLo &&
    reportGroup large cap.value eq hi.value out.markedHiId out.results.markedHi &&
    reportGroup large cap.value eq qlo.value out.quotaLoId out.results.quotaLo &&
    reportGroup large cap.value eq qhi.value out.quotaHiId out.results.quotaHi &&
    decide (out.results.empty.val=(if qlo.value.isNone then 1 else 0))
  ⟨check,cap.bitOperations+lo.bitOperations+hi.bitOperations+qlo.bitOperations+qhi.bitOperations+2048*F⟩

theorem output_work_value {w : Nat} (large : 12<2^w) (scores : List Weight) (out : OutputPacket w) :
    (outputWork large scores out).value=checkOutput large (getScore scores) out := by
  simp only [outputWork,pick_work_value,report_group_exact,checkOutput]

theorem output_work_cost {w : Nat} (large : 12<2^w) (scores : List Weight) (out : OutputPacket w)
    (small : scores.length≤10) :
    (outputWork large scores out).bitOperations≤(8*w+3688)*fee (parserWidth w) := by
  let F := fee (parserWidth w)
  have lo := pick_work_cost F scores small markedLow
  have hi := pick_work_cost F scores small markedHigh
  have qlo := pick_work_cost F scores small quotaLow
  have qhi := pick_work_cost F scores small quotaHigh
  change _≤488*F at lo hi
  change _≤328*F at qlo qhi
  simp only [outputWork,double_cost,Nat.zero_add]
  change _≤(8*w+3688)*fee (parserWidth w)
  dsimp only [F] at lo hi qlo qhi
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end Ohlc.CompleteVerifier



