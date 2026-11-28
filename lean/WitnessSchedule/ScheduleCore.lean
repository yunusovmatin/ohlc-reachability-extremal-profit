import WitnessSchedule.Steps
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit MatrixStore
attribute [local irreducible] joinRecord identityRecord

def slots (t : Nat) : Nat := 2*binaryDepth t+1
def powerFee (n q : Nat) : Nat := 600*(n+1)^3*fee q

theorem slots_zero : slots 0=1 := by simp [slots,binary_depth_zero]
theorem slots_step (t : Nat) (nz : t≠0) : slots t=slots (t/2)+2 := by
  unfold slots
  rw [binary_depth_step t nz]
  omega

def splitBits (t : Nat) : BitWork (Nat×Nat) :=
  ⟨(t/2,t%2),2*school (natWidth t) 2⟩

theorem split_bound (q t : Nat) (pos : 1≤q) (small : t<2^q) :
    (splitBits t).bitOperations≤2*fee q := by
  have width := word_width pos (⟨t,small⟩ : Word q)
  exact Nat.mul_le_mul_left 2 (padded_school q _ _ (by change natWidth t≤q at width; omega) (by omega))

theorem mul_matrix_bound {n a b : Nat} (l r : Dense n) (h : MatrixBound a l) (k : MatrixBound b r) :
    MatrixBound (a+b) (denseProduct l r) := by
  have result := product_bounded l r h k
  rwa [Total.product_work_value] at result

theorem count_word {q n : Nat} {H : Heap q} {dim : Dimension q n} {x y : RootWords q} {l r : Roots n}
    (a : RootRep H dim x l) (b : RootRep H dim y r) (bound : l.count+r.count<2^q) :
    x.count.val+y.count.val<2^q := by rwa [a.2.2,b.2.2]

theorem join_fits {q n a b : Nat} (H : Heap q) (dim : Dimension q n) (x y : RootWords q)
    (l r : Roots n) (lx : RootRep H dim x l) (ry : RootRep H dim y r)
    (ml : MatrixBound a l.matrix) (mr : MatrixBound b r.matrix) (h : a+b<2^q) :
    ∀i j,Fits q (dot H x.score y.score dim i j n (Nat.le_refl _)).value :=
  product_fits_from_bounds H x.score y.score dim l.matrix r.matrix lx.1 ry.1 ml mr h

structure RunOK {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (out : Action q (Current q)) (s : Witness.State n) (B k : Nat) : Prop where
  dir : DirRep out.heap large sp dim out.value.dir s.pool
  root : RootRep out.heap dim out.value.root s.roots
  bound : MatrixBound B s.roots.matrix
  frame : Extension H out.heap
  next : out.heap.next≤H.next+k*stepSpan n
  words : out.heap.allocatedWords≤H.allocatedWords+k*stepWords n
  cost : out.bitOperations≤k*powerFee n q

structure RunResult {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (s : Witness.State n) (B k : Nat) where
  out : Action q (Current q)
  ok : RunOK H large sp dim out s B k

theorem overhead_limit (n q : Nat) : 2*stepCost n q+34*fee q≤2*powerFee n q := by
  have h := Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 34 (Nat.one_le_pow 3 (n+1) (by omega)))
  dsimp only [stepCost,powerFee]
  simp only [Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem zero_overhead (n q : Nat) : stepCost n q+8*fee q≤powerFee n q := by
  have h := Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 8 (Nat.one_le_pow 3 (n+1) (by omega)))
  dsimp only [stepCost,powerFee]
  simp only [Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem combine_bound (a b c F k : Nat) (ha : a≤k*F) (hb : b+c≤2*F) : a+b+c≤(k+2)*F := by
  rw [Nat.add_mul]
  omega

theorem half_room (q n t next : Nat) (nz : t≠0) (room : next+slots t*stepSpan n<2^q) :
    next+slots (t/2)*stepSpan n<2^q := by
  rw [slots_step t nz,Nat.add_mul] at room
  omega

theorem square_room (q n t next half : Nat) (nz : t≠0) (room : next+slots t*stepSpan n<2^q)
    (h : half≤next+slots (t/2)*stepSpan n) : half+2*stepSpan n<2^q := by
  rw [slots_step t nz,Nat.add_mul] at room
  omega

end Ohlc.WitnessSchedule
