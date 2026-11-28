import MatrixStore.Dot

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

def encoded {q : Nat} (large : 12<2^q) (x : BitWork Weight) (fits : Fits q x.value) : BitWork (Wire q):=
  ⟨encodeWeight q (by omega) x.value fits,x.bitOperations+6*fee q⟩

theorem encoded_value {q : Nat} (large : 12<2^q) (x : BitWork Weight) (fits : Fits q x.value) :
    decodeWire (encoded large x fits).value=x.value:=decode_encode_weight q (by omega) x.value fits

def product {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) : Action q (Word q):=
  materialise H large dim room (fun i j=>encoded large (dot H a b dim i j n (Nat.le_refl _)) (fits i j))

theorem product_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value)
    (A B : Dense n) (arep : MatrixRep H a dim A) (brep : MatrixRep H b dim B) :
    MatrixRep (product H large a b dim room fits).heap (product H large a b dim room fits).value dim
      (NumericalBit.product q A B).value := by
  have exact : (fun i j=>decodeWire (encoded large (dot H a b dim i j n (Nat.le_refl _)) (fits i j)).value)=
      (fun i j=>aggregate (List.finRange n) (fun k=>times (entries A i k) (entries B k j))):=by
    funext i j
    rw [encoded_value,dot_value H a b dim A B arep brep,below_full]
  have rep:=materialise_rep H large dim room (fun i j=>encoded large (dot H a b dim i j n (Nat.le_refl _)) (fits i j))
  rw [exact] at rep
  rw [NumericalBit.product_value,product_work_value]
  exact rep

theorem product_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
    Extension H (product H large a b dim room fits).heap:=materialise_extension H large dim room _

theorem product_next {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
    (product H large a b dim room fits).heap.next=H.next+2*n+1:=materialise_next H large dim room _

theorem product_words {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
    (product H large a b dim room fits).heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2:=
  materialise_words H large dim room _

theorem product_cost_combine (n F X : Nat)
    (h : X≤2*n*n*((24*n+7)*F)+(16*n*n+46*n+22)*F) : X≤200*(n+1)^3*F := by grind

theorem product_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
    (product H large a b dim room fits).bitOperations≤200*(n+1)^3*fee q := by
  have callback : ∀i j,(encoded large (dot H a b dim i j n (Nat.le_refl _)) (fits i j)).bitOperations≤(24*n+7)*fee q:=by
    intro i j
    have h:=dot_cost H large a b dim i j n (Nat.le_refl _)
    change _+6*fee q≤_
    simp only [Nat.add_mul] at h ⊢;omega
  have bound:=materialise_cost H large dim room (fun i j=>encoded large (dot H a b dim i j n (Nat.le_refl _)) (fits i j))
    ((24*n+7)*fee q) callback
  exact product_cost_combine n (fee q) _ bound

/-- A local lemma with explicit mathematical data bounds. These are not
    discharged for the whole closure/powering schedule by this statement. -/
theorem product_fits_from_bounds {q n r s : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
    (A B : Dense n) (arep : MatrixRep H a dim A) (brep : MatrixRep H b dim B)
    (ha : MatrixBound r A) (hb : MatrixBound s B) (small : r+s<2^q) :
    ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value := by
  intro i j
  have bound:=aggregate_bounded (r+s) (below n n (Nat.le_refl _))
    (fun k=>times (entries A i k) (entries B k j)) (fun k _=>times_bounded (ha i k) (hb k j))
  rw [←dot_value H a b dim A B arep brep] at bound
  cases val : (dot H a b dim i j n (Nat.le_refl _)).value with
  | infinity=>trivial
  | finite z=>rw [val] at bound;exact Nat.lt_of_le_of_lt bound small

end MatrixStore
end Ohlc
