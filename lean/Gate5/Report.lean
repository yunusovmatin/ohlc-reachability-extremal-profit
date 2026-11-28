import Gate5.Handoff
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery

def pickStored {q : Nat} (dst : Scores q) : List (Fin 10) → BitWork (Option (Fin 10 × Int))
  | [] => ⟨none,8*fee q⟩
  | i::is =>
    let head := loadScore dst i
    let tail := pickStored dst is
    ⟨choosePick (liftPick i head.value) tail.value,head.bitOperations+tail.bitOperations+32*fee q⟩

theorem pick_stored_exact {q : Nat} (dst : Scores q) (ids : List (Fin 10)) :
    (pickStored dst ids).value=select (fun i=>(loadScore dst i).value) ids ∧
    (pickStored dst ids).bitOperations=(46*ids.length+8)*fee q := by
  induction ids with
  | nil => exact ⟨rfl,rfl⟩
  | cons i is ih =>
    constructor
    · simp only [pickStored,select,ih.1]
    · simp only [pickStored,load_score_cost,ih.2,List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one]
      omega

def outputStored {w q : Nat} (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (scores : Scores q) (out : OutputPacket w) : BitWork Bool :=
  let lo := pickStored scores markedLow
  let hi := pickStored scores markedHigh
  let qlo := pickStored scores quotaLow
  let qhi := pickStored scores quotaHigh
  let check := reportGroup large cap eq lo.value out.markedLoId out.results.markedLo &&
    reportGroup large cap eq hi.value out.markedHiId out.results.markedHi &&
    reportGroup large cap eq qlo.value out.quotaLoId out.results.quotaLo &&
    reportGroup large cap eq qhi.value out.quotaHiId out.results.quotaHi &&
    decide (out.results.empty.val=(if qlo.value.isNone then 1 else 0))
  ⟨check,lo.bitOperations+hi.bitOperations+qlo.bitOperations+qhi.bitOperations+
    2048*fee (parserWidth w)⟩

theorem output_stored_exact {w q : Nat} (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (scores : Scores q) (out : OutputPacket w) :
    (outputStored large cap eq scores out).value=checkOutput large (fun i=>(loadScore scores i).value) out ∧
    (outputStored large cap eq scores out).bitOperations=492*fee q+2048*fee (parserWidth w) := by
  constructor
  · have group (ids : List (Fin 10)) (winner : Word w) (claim : Wire w) :
        reportGroup large cap eq (select (fun i=>(loadScore scores i).value) ids) winner claim=
          groupCheck large (fun i=>(loadScore scores i).value) ids winner claim := by
      unfold reportGroup groupCheck
      cases h : select (fun i=>(loadScore scores i).value) ids <;> simp only [h,weight_bound_exact]
    simp only [outputStored,(pick_stored_exact scores _).1,group,checkOutput]
  · unfold outputStored
    dsimp only
    rw [(pick_stored_exact scores markedLow).2,(pick_stored_exact scores markedHigh).2,
        (pick_stored_exact scores quotaLow).2,(pick_stored_exact scores quotaHigh).2]
    change 146*fee q+146*fee q+100*fee q+100*fee q+_ = _
    omega

def readReport {w q : Nat} (large : 12<2^w) (d : Bank (parserWidth w) 166)
    (scores : Scores q) : BitWork Bool :=
  let c := doubleWork (parserWidth w) w 1 0
  let ce : c.value=2^w := by rw [double_value,Nat.one_mul]
  let words := readDirectoryFields d c.value ce 16 0 (by decide)
  let fixed := c.bitOperations+words.bitOperations+256*fee (parserWidth w)
  match words.value.bind outputOfFields with
  | none => ⟨false,fixed⟩
  | some out =>
    let check := outputStored large c.value ce scores out
    ⟨check.value,fixed+check.bitOperations⟩

theorem read_report_exact {w q : Nat} (large : 12<2^w) (d : Bank (parserWidth w) 166)
    (scores : Scores q) (v : View w) (rep : DirectoryRep d v) :
    (readReport large d scores).value=checkOutput large (fun i=>(loadScore scores i).value) v.output := by
  let cap := doubleWork (parserWidth w) w 1 0
  have ce : cap.value=2^w := by unfold cap;rw [double_value,Nat.one_mul]
  have fields := read_directory_fields_exact d cap.value ce (outputFields v.output) 0
    (by rw [output_fields_length];decide)
    (fun j=> by
      have z : j.val<(outputFields v.output).length := j.isLt
      have bound : j.val<16 := Nat.lt_of_lt_of_le z (Nat.le_of_eq (output_fields_length _))
      simpa only [Nat.zero_add] using encoded_output_fields d v rep ⟨j.val,bound⟩)
  have read : (readDirectoryFields d cap.value ce 16 0 (by decide)).value=some (outputFields v.output) := by
    simpa only [output_fields_length] using fields
  unfold readReport
  dsimp only
  change (match (readDirectoryFields d cap.value ce 16 0 (by decide)).value.bind outputOfFields with
    | none=>⟨false,_⟩
    | some out=>⟨(outputStored large cap.value ce scores out).value,_⟩ : BitWork Bool).value=_
  rw [read,Option.bind_some,output_fields_roundtrip]
  exact (output_stored_exact large _ ce scores v.output).1

theorem read_report_cost {w q : Nat} (large : 12<2^w) (d : Bank (parserWidth w) 166)
    (scores : Scores q) :
    (readReport large d scores).bitOperations≤492*fee q+(8*w+2528)*fee (parserWidth w) := by
  unfold readReport
  dsimp only
  let c := doubleWork (parserWidth w) w 1 0
  have ce : c.value=2^w := by unfold c;rw [double_value,Nat.one_mul]
  have dcost := read_directory_fields_cost d c.value ce 16 0 (by decide)
  have cap := double_cost (parserWidth w) w 1 0
  rw [Nat.zero_add] at cap
  change c.bitOperations=(8*w+8)*fee (parserWidth w) at cap
  change (readDirectoryFields d c.value ce 16 0 (by decide)).bitOperations≤216*fee (parserWidth w) at dcost
  split
  · change c.bitOperations+(readDirectoryFields d c.value ce 16 0 (by decide)).bitOperations+
      256*fee (parserWidth w)≤_
    simp only [Nat.add_mul] at cap ⊢
    omega
  · rename_i out _
    have h := (output_stored_exact large c.value ce scores out).2
    change c.bitOperations+(readDirectoryFields d c.value ce 16 0 (by decide)).bitOperations+
      256*fee (parserWidth w)+(outputStored large c.value ce scores out).bitOperations≤_
    simp only [Nat.add_mul] at cap ⊢
    omega

end Ohlc.Gate5
