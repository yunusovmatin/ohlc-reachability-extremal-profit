import RankedStore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

def stride (n : Nat) : Nat:=2*n+1
def footprint (n : Nat) : Nat:=n*(2*n+6)+n+2
def matrixCount (t : Nat) : Nat:=2*binaryDepth t+1
def powerNodes (n t : Nat) : Nat:=matrixCount t*stride n
def powerWords (n t : Nat) : Nat:=matrixCount t*footprint n

theorem valid_product_fits {q n r s : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
 (av : MatrixValid H a dim r) (bv : MatrixValid H b dim s) (small : r+s<2^q) :
 ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value := by
 obtain ⟨A,ar,ab⟩:=av;obtain ⟨B,br,bb⟩:=bv
 exact product_fits_from_bounds H a b dim A B ar br ab bb small

theorem valid_product {q n r s : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
 (av : MatrixValid H a dim r) (bv : MatrixValid H b dim s)
 (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
 MatrixValid (product H large a b dim room fits).heap (product H large a b dim room fits).value dim (r+s) := by
 obtain ⟨A,ar,ab⟩:=av;obtain ⟨B,br,bb⟩:=bv
 refine ⟨(NumericalBit.product q A B).value,product_rep H large a b dim room fits A B ar br,?_⟩
 rw [NumericalBit.product_value]
 exact product_bounded A B ab bb

theorem valid_mono {q n r s : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n)
 (v : MatrixValid H ref dim r) (le : r≤s) : MatrixValid H ref dim s := by
 obtain ⟨D,rep,bound⟩:=v;exact ⟨D,rep,matrix_bound_mono le bound⟩

def Safe {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) (t : Nat) : Prop :=
 ∃M,MatrixValid H ref dim M ∧ (t+1)*M<2^q

theorem safe_half {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) (t : Nat)
 (safe : Safe H ref dim t) : Safe H ref dim (t/2) := by
 obtain ⟨M,av,data⟩:=safe
 exact ⟨M,av,Nat.lt_of_le_of_lt (Nat.mul_le_mul_right M (by omega)) data⟩

theorem count_step (t : Nat) (positive : t≠0) : matrixCount t=matrixCount (t/2)+2 := by
 rw [matrixCount,binary_depth_step t positive];dsimp only [matrixCount];omega

theorem depth_zero : matrixCount 0=1:=by rw [matrixCount,binary_depth_zero]

theorem half_encoded {q : Nat} (x : Word q) : (halfBits x.val).value<2^q :=
 Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt

def halfWord {q : Nat} (x : Word q) : BitWork (Word q):=
 let v:=halfBits x.val
 ⟨⟨v.value,half_encoded x⟩,v.bitOperations+4*fee q⟩

def parityWord {q : Nat} (x : Word q) : BitWork Nat:=
 let v:=parityBits x.val
 ⟨v.value,v.bitOperations+4*fee q⟩

theorem controls_cost {q : Nat} (large : 12<2^q) (x : Word q) :
 (halfWord x).bitOperations+(parityWord x).bitOperations≤10*fee q := by
 have positive : 1≤q:=by cases q with | zero=>simp at large | succ k=>omega
 have w:=word_width positive x
 dsimp only [halfWord,parityWord,halfBits,parityBits,fee]
 have sq : q+1≤(q+3)^2:=by have h:=Nat.mul_le_mul_left (q+3) (show 1≤q+3 by omega);simp only [Nat.mul_one,←Nat.pow_two] at h;omega
 omega
end Ohlc.PowerStore
