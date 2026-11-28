import GuardedVerifier.ParseEntry
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.GuardedVerifier
open Storage Bit Arena Witness WitnessCertificate

/-- A failed index consumes at most the physically present list. -/
def listRead {α : Type} (F : Nat) : List α → Nat → BitWork (Option α)
  | [],_ => ⟨none,4*F⟩
  | a::_,0 => ⟨some a,8*F⟩
  | _::as,k+1 =>
    let r := listRead F as k
    ⟨r.value,r.bitOperations+12*F⟩

theorem list_read_value {α : Type} (F : Nat) (xs : List α) (i : Nat) :
    (listRead F xs i).value=xs[i]? := by
  induction xs generalizing i with
  | nil => simp [listRead]
  | cons a as ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

theorem list_read_cost {α : Type} (F : Nat) (xs : List α) (i : Nat) :
    (listRead F xs i).bitOperations≤(12*xs.length+8)*F := by
  induction xs generalizing i with
  | nil => exact Nat.mul_le_mul_right _ (show (4 : Nat)≤8 by decide)
  | cons a as ih =>
    cases i with
    | zero =>
      change 8*F≤(12*(as.length+1)+8)*F
      exact Nat.mul_le_mul_right _ (by omega)
    | succ i =>
      have bound := ih i
      change (listRead F as i).bitOperations+12*F≤(12*(as.length+1)+8)*F
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at bound ⊢
      omega

theorem cell_index_width {w n : Nat} (d : Word w) (dim : n<2^w) (key : Ref n)
    (valid : InStages d.val key) : cellIndex d.val key<2^parserWidth w := by
  let a := 2^w
  have ap : 0<a := Nat.two_pow_pos _
  have an : n≤a := Nat.le_of_lt dim
  have ad : d.val≤a := Nat.le_of_lt d.isLt
  have sq := Nat.mul_le_mul an an
  have addBound : a*a+a≤2*(a*a) := by
    have grows := Nat.mul_le_mul_left a (show 1≤a by omega)
    rw [Nat.mul_one] at grows
    omega
  have target : 6*(a*(a*a))<2^parserWidth w := by
    unfold parserWidth
    rw [Nat.pow_add,show 3*w=w+(w+w) by omega,Nat.pow_add,Nat.pow_add]
    change 6*(a*(a*a))<(a*(a*a))*1024
    have pos : 0<a*(a*a) := Nat.mul_pos ap (Nat.mul_pos ap ap)
    rw [Nat.mul_comm (a*(a*a)) 1024]
    omega
  have small : 4*(a*a)≤6*(a*(a*a)) := by
    have h := Nat.mul_le_mul_right (a*a) (show 1≤a by omega)
    rw [Nat.one_mul] at h
    omega
  cases key with
  | inl k =>
    have first := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt k.start.isLt) an) an
    have last := Nat.le_trans (Nat.le_of_lt k.finish.isLt) an
    have block : (if k.isPath then n*n else 0)≤a*a := by split <;> omega
    have v : cellIndex d.val (.inl k)≤4*(a*a) := by
      simp only [cellIndex]
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans v small) target
  | inr v =>
    rcases v with ⟨s,i,j⟩
    have first := Nat.mul_le_mul (Nat.le_trans (Nat.le_of_lt i.isLt) an) an
    have last := Nat.le_trans (Nat.le_of_lt j.isLt) an
    have sd : 2+(d.val-1-s)≤3*a := by omega
    have block := Nat.mul_le_mul sd sq
    have each : cellIndex d.val (.inr (s,i,j))≤5*(a*(a*a)) := by
      simp only [cellIndex]
      have h := Nat.mul_le_mul_right (a*a) (show 1≤a by omega)
      rw [Nat.one_mul] at h
      rw [Nat.mul_assoc] at block
      omega
    exact Nat.lt_of_le_of_lt (Nat.le_trans each (Nat.mul_le_mul_right _ (by decide))) target

def lookupWork {n : Nat} (w d : Nat) (cells : List (Cell n)) (key : Ref n) :
    BitWork (Option (Cell n)) :=
  let F := fee (parserWidth w)
  if InStages d key then
    let r := listRead F cells (cellIndex d key)
    ⟨r.value,r.bitOperations+128*F⟩
  else ⟨none,128*F⟩

theorem lookup_work_value {n : Nat} (w d : Nat) (cells : List (Cell n)) (key : Ref n) :
    (lookupWork w d cells key).value=decodedLookup d cells key := by
  by_cases valid : InStages d key
  · simp only [lookupWork,decodedLookup,if_pos valid,list_read_value]
  · simp only [lookupWork,decodedLookup,if_neg valid]

theorem lookup_work_cost {n : Nat} (w d : Nat) (cells : List (Cell n)) (key : Ref n) :
    (lookupWork w d cells key).bitOperations≤(12*cells.length+136)*fee (parserWidth w) := by
  unfold lookupWork
  dsimp only
  split
  · have bound := list_read_cost (fee (parserWidth w)) cells (cellIndex d key)
    dsimp only
    simp only [Nat.add_mul] at bound ⊢
    omega
  · exact Nat.mul_le_mul_right _ (by omega)

end Ohlc.GuardedVerifier

