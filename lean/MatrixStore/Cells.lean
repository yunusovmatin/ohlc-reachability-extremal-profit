import MatrixStore.Matrix

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

/-- Read the row reference, then both tagged scalar fields. -/
def readEncoded {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) (i j : Fin n) : BitWork (Wire q):=
  let row:=readWord H ref (payloadOffset dim i)
  let scalar:=readWire H row.value dim j
  ⟨scalar.value,row.bitOperations+scalar.bitOperations+2*fee q⟩

theorem read_encoded_value {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n)
    (D : Dense n) (rep : MatrixRep H ref dim D) (i j : Fin n) :
    decodeWire (readEncoded H ref dim i j).value=entries D i j := (rep.rows i).contents j

theorem read_encoded_cost {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) (i j : Fin n) :
    (readEncoded H ref dim i j).bitOperations=6*fee q := by
  dsimp only [readEncoded,readWord,readWire];omega

def copyMatrix {q n : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : Action q (Word q):=
  materialise H large dim room (readEncoded H ref dim)

theorem copy_matrix_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) (D : Dense n) (rep : MatrixRep H ref dim D) :
    MatrixRep (copyMatrix H large ref dim room).heap (copyMatrix H large ref dim room).value dim D := by
  have value : (fun i j=>decodeWire (readEncoded H ref dim i j).value)=entries D:=by
    funext i j;exact read_encoded_value H ref dim D rep i j
  have result:=materialise_rep H large dim room (readEncoded H ref dim)
  rw [value,tabulate_entries] at result
  exact result

theorem copy_matrix_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : Extension H (copyMatrix H large ref dim room).heap:=
  materialise_extension H large dim room _

theorem copy_cost_combine (n F X : Nat)
    (h : X≤2*n*n*(6*F)+(16*n*n+46*n+22)*F) :
    X≤(28*n*n+46*n+22)*F := by grind

theorem copy_matrix_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) :
    (copyMatrix H large ref dim room).bitOperations≤(28*n*n+46*n+22)*fee q := by
  have bound:=materialise_cost H large dim room (readEncoded H ref dim) (6*fee q)
    (fun i j=>Nat.le_of_eq (read_encoded_cost H ref dim i j))
  change (materialise H large dim room _).bitOperations≤_
  exact copy_cost_combine n (fee q) _ bound

theorem wire_bounded {q : Nat} (w : Wire q) : Bounded (2^q) (decodeWire w) := by
  dsimp only [decodeWire]
  split
  · trivial
  · split
    · change w.payload.val≤2^q;have h:=w.payload.isLt;omega
    · change w.payload.val+1≤2^q;have h:=w.payload.isLt;omega

theorem padded_school (q a b : Nat) (ha : a≤q+5) (hb : b≤q+5) : school a b≤fee q := by
  have step : a+b+1≤4*(q+3):=by omega
  have sq:=Nat.pow_le_pow_left step 2
  have mul:=Nat.mul_le_mul_left 8 sq
  rw [Nat.mul_pow] at mul
  dsimp only [school,fee]
  simp only [Nat.reducePow,Nat.mul_assoc] at mul ⊢
  omega

theorem scalar_sum_width (q : Nat) (w : Weight) (h : Bounded (2*2^q) w) : wordWidth w≤q+4 := by
  have a:=word_from_bound h
  have pow : 2*2^q=2^(q+1):=by rw [Nat.pow_succ];omega
  rw [pow] at a
  have b:=nat_width_at_power (2^(q+1)) (q+1) (Nat.le_refl _)
  omega

end MatrixStore
end Ohlc
