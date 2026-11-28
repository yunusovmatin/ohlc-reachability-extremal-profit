import WitnessSchedule.Bounds
set_option autoImplicit false
namespace Ohlc.WitnessSchedule
open Weighted Tropical Total Storage Bit MatrixStore

/-- Explicit bit-length scan for an encoded nonnegative scalar.
    One pass tests zero, divides by two and increments the result.
    The charge includes all scalar copies and control in that pass. -/
def scanDepth (q t : Nat) : BitWork Nat :=
  if h : t=0 then ⟨0,16*(q+3)⟩ else
    let a := scanDepth q (t/2)
    ⟨a.value+1,a.bitOperations+16*(q+3)⟩
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem scan_depth_value (q t : Nat) : (scanDepth q t).value=binaryDepth t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t=0
    · subst t; rw [scanDepth,dif_pos rfl,binary_depth_zero]
    · have lt : t/2<t := Nat.div_lt_self (by omega) (by decide)
      rw [scanDepth,dif_neg h,binary_depth_step t h]
      change (scanDepth q (t/2)).value+1=binaryDepth (t/2)+1
      rw [ih _ lt]

theorem scan_depth_cost (q t : Nat) :
    (scanDepth q t).bitOperations=(binaryDepth t+1)*(16*(q+3)) := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h : t=0
    · subst t; rw [scanDepth,dif_pos rfl,binary_depth_zero]; simp
    · have lt : t/2<t := Nat.div_lt_self (by omega) (by decide)
      rw [scanDepth,dif_neg h,binary_depth_step t h]
      change (scanDepth q (t/2)).bitOperations+16*(q+3)=_
      rw [ih _ lt]
      simp only [Nat.add_mul,Nat.one_mul]

theorem scan_depth_fits_charge (q t : Nat) (width : binaryDepth t≤q) :
    (scanDepth q t).bitOperations≤fee q := by
  rw [scan_depth_cost]
  have h := Nat.mul_le_mul_right (16*(q+3)) (show binaryDepth t+1≤q+3 by omega)
  apply Nat.le_trans h
  calc
    _=16*(q+3)^2 := by rw [Nat.pow_two]; ac_rfl
    _≤_ := Nat.mul_le_mul_right _ (by decide : 16≤2048)

theorem depth_count (I : Instance) : binaryDepth (N I)=countLog I := by
  unfold countLog
  by_cases h : N I=0
  · rw [h,binary_depth_zero,ceilLog2]; rfl
  · have big : ¬N I+1≤1 := by omega
    rw [ceilLog2,if_neg big,Nat.add_sub_cancel,binary_depth_log,if_neg h]

/-- Width initialisation by the declared binary-store model. Candle counting
    walks the input spine once. Price fields are shared by reference. -/
def layoutWork (I : Instance) (b : Nat) : BitWork Nat :=
  let q := globalWidth I b
  let count := Frontend.countInput q I.bars
  let k := scanDepth q I.params.K
  let n := scanDepth q count.value
  ⟨16*(b+k.value+n.value+4),count.bitOperations+k.bitOperations+n.bitOperations+16*fee q⟩

theorem layout_work_value (I : Instance) (b : Nat) : (layoutWork I b).value=globalWidth I b := by
  dsimp only [layoutWork]
  rw [scan_depth_value,scan_depth_value,Frontend.count_input_value]
  change 16*(b+binaryDepth I.params.K+binaryDepth (N I)+4)=_
  rw [←ceil_log2_quota,depth_count]
  rfl

theorem layout_work_charge (I : Instance) (b : Nat) :
    (layoutWork I b).bitOperations≤21*(N I+1)*fee (globalWidth I b) := by
  let q := globalWidth I b
  have k : binaryDepth I.params.K≤q := by
    rw [←ceil_log2_quota]
    dsimp only [q,globalWidth,combinedWidth]
    omega
  have n : binaryDepth (N I)≤q := by
    rw [depth_count]
    dsimp only [q,globalWidth,combinedWidth]
    omega
  have a := scan_depth_fits_charge q _ k
  have z := scan_depth_fits_charge q _ n
  dsimp only [layoutWork]
  rw [Frontend.count_input_value,Frontend.count_input_cost]
  change (3*N I+2)*fee q+(scanDepth q I.params.K).bitOperations+(scanDepth q (N I)).bitOperations+16*fee q≤_
  have h := Nat.mul_le_mul_right (fee q) (show 3*N I+20≤21*(N I+1) by omega)
  change _≤21*(N I+1)*fee q
  simp only [Nat.add_mul] at h ⊢
  omega

end Ohlc.WitnessSchedule
