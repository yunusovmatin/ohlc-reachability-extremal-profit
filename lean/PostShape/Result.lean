import PostShape.Optional
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.PostShape
open Weighted Storage Bit Arena Tropical CompleteVerifier GuardedVerifier
open Continuation RecordStore WitnessCertificate StoredNodes

def widthPlusThreeLarge (I : Instance) (b : Nat) :
    12<2^(globalWidth I b+3) :=
  Nat.lt_of_lt_of_le (global_large I b)
    (Nat.pow_le_pow_right (by decide : 0<2) (by omega))

def putResultAt (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (v : Option Weight) (fits : ∀ z, v=some z → Fits (globalWidth I b+3) z) :
    Action (globalWidth I b+3) (Word (globalWidth I b+3)) :=
  let out := @putOptional (w+3) (by rw [width];exact widthPlusThreeLarge I b)
    v (by rw [width]; exact fits)
  cast (congrArg (fun k=>Action (k+3) (Word (k+3))) width) out

theorem put_result_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b)
    (v : Option Weight) (fits : ∀ z, v=some z → Fits (globalWidth I b+3) z) :
    putResultAt I b w width v fits=putOptional (widthPlusThreeLarge I b) v fits := by
  subst w
  rfl

/-- Public stored result. The actual evaluator uses one initial configuration
    and allocates an output record on every branch. -/
def readStored (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    Action (globalWidth I b+3) (Word (globalWidth I b+3)) :=
  let c := configuration I b
  let w := c.value+1
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let ce : cap.value=2^(globalWidth I b+1) := by
    rw [double_value,Nat.one_mul]
    change 2^((configuration I b).value+1)=_
    rw [configuration_value]
  let out := evaluateObserved I b fit i x H d cap.value ce (fee q) c.value (configuration_value I b)
  have fits : ∀ z, out.value=some z → Fits (globalWidth I b+3) z := by
    intro z hz
    have eq := evaluate_some_score I b fit i x H d cap.value ce (fee q) c.value (configuration_value I b) z hz
    apply score_width_fits
    rw [←eq]
    exact score_field_width I b fit i
  let record := putResultAt I b c.value (configuration_value I b) out.value fits
  ⟨record.value,record.heap,c.bitOperations+cap.bitOperations+out.bitOperations+16*fee q+
    record.bitOperations⟩

theorem stored_result_core (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166) :
    let out := readStored I b fit i x H d
    let core := readObserved I b fit i x H d
    (readOptional out.heap (widthPlusThreeLarge I b) out.value).value=core.value ∧
    out.value.val=1 ∧ out.heap.next=2 ∧ out.heap.allocatedWords=5 ∧
    out.bitOperations≤core.bitOperations+33*fee (globalWidth I b+3) ∧
    (readOptional out.heap (widthPlusThreeLarge I b) out.value).bitOperations=
      15*fee (globalWidth I b+3) := by
  unfold readStored readObserved
  dsimp only
  have record (w : Nat) (width : w=globalWidth I b)
      (core : BitWork (Option Weight)) (fits : ∀ z,core.value=some z → Fits (globalWidth I b+3) z) :
      let result := putResultAt I b w width core.value fits
      (readOptional result.heap (widthPlusThreeLarge I b) result.value).value=core.value ∧
      result.value.val=1 ∧ result.heap.next=2 ∧ result.heap.allocatedWords=5 ∧
      result.bitOperations≤33*fee (globalWidth I b+3) ∧
      (readOptional result.heap (widthPlusThreeLarge I b) result.value).bitOperations=
        15*fee (globalWidth I b+3) := by
    dsimp only
    rw [put_result_at_exact]
    exact optional_store_contract _ _ _
  obtain ⟨eq,addr,num,words,cost,read⟩ := record (configuration I b).value (configuration_value I b) _ _
  exact ⟨eq,addr,num,words,Nat.add_le_add_left cost _,read⟩

end Ohlc.PostShape
