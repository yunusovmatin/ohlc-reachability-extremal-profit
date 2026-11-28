import MatrixStore.Cells

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace MatrixStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem aggregate_snoc {α : Type} (xs : List α) (x : α) (f : α→Weight) :
    aggregate (xs++[x]) f=choose (f x) (aggregate xs f) := by
  induction xs with
  | nil=>simp only [List.nil_append,aggregate,choose_infinity_right]
  | cons y ys ih=>
    simp only [List.cons_append,aggregate,ih]
    rw [←choose_assoc,choose_comm (f y) (f x),choose_assoc]

def dot {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n) (i j : Fin n) :
    (m : Nat)→m≤n→BitWork Weight
  | 0,_=>⟨.infinity,fee q⟩
  | m+1,h=>
    let left:=readEncoded H a dim i ⟨m,by omega⟩
    let right:=readEncoded H b dim ⟨m,by omega⟩ j
    let term:=timesBits (decodeWire left.value) (decodeWire right.value)
    let tail:=dot H a b dim i j m (by omega)
    let answer:=chooseBits term.value tail.value
    ⟨answer.value,left.bitOperations+right.bitOperations+term.bitOperations+tail.bitOperations+
      answer.bitOperations+8*fee q⟩

theorem dot_value {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
    (A B : Dense n) (arep : MatrixRep H a dim A) (brep : MatrixRep H b dim B)
    (i j : Fin n) (m : Nat) (hm : m≤n) :
    (dot H a b dim i j m hm).value=
      aggregate (below n m hm) (fun k=>times (entries A i k) (entries B k j)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>
    dsimp only [dot,timesBits,chooseBits]
    rw [read_encoded_value H a dim A arep,read_encoded_value H b dim B brep,ih]
    rw [below,aggregate_snoc]

theorem dot_bounded {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
    (i j : Fin n) (m : Nat) (hm : m≤n) : Bounded (2*2^q) (dot H a b dim i j m hm).value := by
  induction m with
  | zero=>trivial
  | succ m ih=>
    have term:=times_bounded (wire_bounded (readEncoded H a dim i (⟨m,by omega⟩ : Fin n)).value)
      (wire_bounded (readEncoded H b dim (⟨m,by omega⟩ : Fin n) j).value)
    have same : 2^q+2^q=2*2^q:=by omega
    rw [same] at term
    exact choose_bounded term (ih (by omega))

theorem dot_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (i j : Fin n) (m : Nat) (hm : m≤n) :
    (dot H a b dim i j m hm).bitOperations≤(24*m+1)*fee q := by
  have positive : 1≤q:=by cases q with | zero=>simp at large | succ k=>omega
  induction m with
  | zero=>simp only [dot,Nat.mul_zero,Nat.zero_add,Nat.one_mul];exact Nat.le_refl _
  | succ m ih=>
    let left:=readEncoded H a dim i (⟨m,by omega⟩ : Fin n)
    let right:=readEncoded H b dim (⟨m,by omega⟩ : Fin n) j
    have lw:=wire_width positive left.value
    have rw0:=wire_width positive right.value
    have multiply:=padded_school q (wordWidth (decodeWire left.value)) (wordWidth (decodeWire right.value)) (by omega) (by omega)
    have tb:=times_bounded (wire_bounded left.value) (wire_bounded right.value)
    have termBound : Bounded (2*2^q) (times (decodeWire left.value) (decodeWire right.value)):=by
      simpa only [Nat.two_mul] using tb
    have tw:=scalar_sum_width q _ termBound
    have dw:=scalar_sum_width q _ (dot_bounded H a b dim i j m (by omega))
    have choose:=padded_school q (wordWidth (times (decodeWire left.value) (decodeWire right.value)))
      (wordWidth (dot H a b dim i j m (by omega)).value) (by omega) (by omega)
    have tail:=ih (by omega)
    dsimp only [dot]
    rw [read_encoded_cost,read_encoded_cost]
    dsimp only [timesBits,chooseBits]
    dsimp only [left,right] at multiply choose
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at tail ⊢
    omega

end MatrixStore
end Ohlc
