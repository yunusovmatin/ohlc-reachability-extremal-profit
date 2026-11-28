import RankedStore.Gate1

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def column {q n : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n) (k i : Fin n) : BitWork Weight:=
  let dot:=MatrixStore.dot H d a dim i k n (Nat.le_refl _)
  let answer:=chooseBits (if i=k then .finite 0 else .infinity) dot.value
  ⟨answer.value,dot.bitOperations+answer.bitOperations+4*fee q⟩

theorem column_value {q n : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n)
    (A D : Dense n) (arep : MatrixRep H a dim A) (drep : MatrixRep H d dim D) (k i : Fin n) :
    (column H a d dim k i).value=(NumericalBit.column q A D k i (NumericalBit.indices q n).value).value := by
  dsimp only [column,chooseBits,NumericalBit.column]
  rw [MatrixStore.dot_value H d a dim D A drep arep,below_full,NumericalBit.indices_value,dot_bits_value,dot_work_value]

theorem diagonal_bounded (q : Nat) {n : Nat} (i k : Fin n) :
    Bounded (2*2^q) (if i=k then .finite 0 else .infinity) := by
  split
  · change (0 : Nat)≤2*2^q;omega
  · trivial

theorem column_bounded {q n : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n) (k i : Fin n) :
    Bounded (2*2^q) (column H a d dim k i).value:=
  choose_bounded (diagonal_bounded q i k) (dot_bounded H d a dim i k n (Nat.le_refl _))

theorem column_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k i : Fin n) :
    (column H a d dim k i).bitOperations≤(24*n+6)*fee q := by
  have dot:=dot_cost H large d a dim i k n (Nat.le_refl _)
  have dw:=scalar_sum_width q _ (dot_bounded H d a dim i k n (Nat.le_refl _))
  have zero : wordWidth (if i=k then .finite 0 else .infinity)≤q+5:=by
    split
    · have z : wordWidth (.finite 0)=3:=by simp [wordWidth,intWidth,natWidth,binary_depth_zero]
      rw [z];omega
    · change (1 : Nat)≤q+5;omega
  have choose:=padded_school q _ _ zero (show wordWidth (MatrixStore.dot H d a dim i k n (Nat.le_refl _)).value≤q+5 by omega)
  dsimp only [column,chooseBits]
  simp only [Nat.add_mul,Nat.mul_assoc] at dot ⊢
  omega

theorem column_fits {q n r s : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n)
    (A D : Dense n) (arep : MatrixRep H a dim A) (drep : MatrixRep H d dim D)
    (ha : MatrixBound r A) (hd : MatrixBound s D) (small : s+r<2^q) (k : Fin n) :
    ∀i,Fits q (column H a d dim k i).value := by
  intro i
  have dot:=aggregate_bounded (s+r) (below n n (Nat.le_refl _))
    (fun j=>times (entries D i j) (entries A j k)) (fun j _=>times_bounded (hd i j) (ha j k))
  rw [←MatrixStore.dot_value H d a dim D A drep arep] at dot
  have diag : Bounded (s+r) (if i=k then .finite 0 else .infinity):=by
    split
    · change (0 : Nat)≤s+r;omega
    · trivial
  have bound:=choose_bounded diag dot
  change Bounded (s+r) (column H a d dim k i).value at bound
  cases value : (column H a d dim k i).value with
  | infinity=>trivial
  | finite z=>rw [value] at bound;exact Nat.lt_of_le_of_lt bound small

def storeColumn {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) : Action q (Word q):=
  makeRow H dim room (fun i=>encoded large (column H a d dim k i) (fits i))

theorem store_column_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) :
    RowRep (storeColumn H large a d dim k fits room).heap (storeColumn H large a d dim k fits room).value dim
      (fun i=>(column H a d dim k i).value) := by
  have rep:=make_row_rep H dim room (fun i=>encoded large (column H a d dim k i) (fits i))
  simpa only [encoded_value] using rep

theorem store_column_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) :
    Extension H (storeColumn H large a d dim k fits room).heap := allocate_extension H _ _ _ room _

theorem store_column_next {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) :
    (storeColumn H large a d dim k fits room).heap.next=H.next+1 := allocate_next H _ _ _ room _

theorem store_column_words {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) :
    (storeColumn H large a d dim k fits room).heap.allocatedWords=H.allocatedWords+2*n+2 := make_row_words H dim room _

theorem column_charge_algebra (n F C : Nat)
    (h : C≤2*n*((24*n+12)*F+4*F)+5*F) : C≤(48*n*n+32*n+5)*F:=by grind

theorem store_column_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+1<2^q) :
    (storeColumn H large a d dim k fits room).bitOperations≤(48*n*n+32*n+5)*fee q := by
  have cb : ∀i,(encoded large (column H a d dim k i) (fits i)).bitOperations≤(24*n+12)*fee q:=by
    intro i
    have h:=column_cost H large a d dim k i
    change _+6*fee q≤_
    simp only [Nat.add_mul] at h ⊢;omega
  have h:=make_row_cost H dim room (fun i=>encoded large (column H a d dim k i) (fits i)) ((24*n+12)*fee q) cb
  exact column_charge_algebra n (fee q) _ h

end RankedStore
end Ohlc
