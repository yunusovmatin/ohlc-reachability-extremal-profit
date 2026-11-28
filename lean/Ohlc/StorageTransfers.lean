import Ohlc.StorageRanks

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

inductive Transfer (q n : Nat) where
  | skip
  | update (one : Bool) (row col : Fin n) (gain : Wire q)

def transferValue {q n : Nat} (D : Scatter.Matrices n) : Transfer q n → Scatter.Matrices n
  | .skip => D
  | .update one i j w => if one then
      ⟨D.zero,Scatter.setCell D.one i j (choose (entries D.one i j) (decodeWire w))⟩
    else ⟨Scatter.setCell D.zero i j (choose (entries D.zero i j) (decodeWire w)),D.one⟩

def transfer {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) : Transfer q n → Action q (Matrices q)
  | .skip => ⟨p,H,fee q⟩
  | .update one i j w =>
      let source := if one then p.one else p.zero
      let result := updateMatrix H source dim room i j w
      ⟨if one then ⟨p.zero,result.value⟩ else ⟨result.value,p.one⟩,result.heap,result.bitOperations+4*fee q⟩

theorem transfer_extension {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) (t : Transfer q n) : Extension H (transfer H p dim room t).heap := by
  cases t with
  | skip => exact extension_refl H
  | update one i j w => exact update_extension H (if one then p.one else p.zero) dim room i j w

theorem transfer_next {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) (t : Transfer q n) : (transfer H p dim room t).heap.next≤H.next+2 := by
  cases t with
  | skip => dsimp only [transfer]; omega
  | update one i j w => exact Nat.le_of_eq (update_next H (if one then p.one else p.zero) dim room i j w)

theorem transfer_words {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) (t : Transfer q n) :
    (transfer H p dim room t).heap.allocatedWords≤H.allocatedWords+3*n+4 := by
  cases t with
  | skip => dsimp only [transfer]; omega
  | update one i j w => exact Nat.le_of_eq (update_words H (if one then p.one else p.zero) dim room i j w)

theorem transfer_cost {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) (t : Transfer q n) :
    (transfer H p dim room t).bitOperations≤(24*n+44)*fee q := by
  cases t with
  | skip => dsimp only [transfer]; simp only [Nat.add_mul,Nat.mul_assoc]; omega
  | update one i j w =>
    have h := update_cost H (if one then p.one else p.zero) dim room i j w
    dsimp only [transfer]
    simp only [Nat.add_mul,Nat.mul_assoc] at h ⊢
    omega

theorem transfer_rep {q n : Nat} (H : Heap q) (p : Matrices q) (dim : Dimension q n)
    (room : H.next+2<2^q) (D : Scatter.Matrices n) (rep : PairRep H p dim D) (t : Transfer q n) :
    PairRep (transfer H p dim room t).heap (transfer H p dim room t).value dim (transferValue D t) := by
  cases t with
  | skip => exact rep
  | update one i j w =>
    cases one with
    | false => exact ⟨update_rep H p.zero dim room D.zero rep.zero i j w,
        matrix_rep_extension (update_extension H p.zero dim room i j w) _ dim _ rep.one⟩
    | true => exact ⟨matrix_rep_extension (update_extension H p.one dim room i j w) _ dim _ rep.zero,
        update_rep H p.one dim room D.one rep.one i j w⟩

def runValue {q n : Nat} : List (Transfer q n) → Scatter.Matrices n → Scatter.Matrices n
  | [],D => D
  | t::ts,D => runValue ts (transferValue D t)

/-- One six-word command-tape item and fixed control are conservatively charged
    twelve word-operation fees per iteration, separately from matrix work. -/
def run {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) : Action q (Matrices q) :=
  match ts with
  | [] => ⟨p,H,fee q⟩
  | t::ts =>
      let head := transfer H p dim (by simp only [List.length_cons,Nat.mul_add] at room; omega) t
      let tail := run dim ts head.heap head.value (by
        have h := transfer_next H p dim (by simp only [List.length_cons,Nat.mul_add] at room; omega) t
        change (transfer H p dim _ t).heap.next+2*ts.length<2^q
        simp only [List.length_cons,Nat.mul_add] at room; omega)
      ⟨tail.value,tail.heap,head.bitOperations+tail.bitOperations+12*fee q⟩

theorem run_rep {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) (D : Scatter.Matrices n) (rep : PairRep H p dim D) :
    PairRep (run dim ts H p room).heap (run dim ts H p room).value dim (runValue ts D) := by
  induction ts generalizing H p D with
  | nil => exact rep
  | cons t ts ih => exact ih _ _ _ _ (transfer_rep H p dim _ D rep t)

theorem run_next {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) : (run dim ts H p room).heap.next≤H.next+2*ts.length := by
  induction ts generalizing H p with
  | nil => dsimp only [run,List.length_nil]; omega
  | cons t ts ih =>
    have h := transfer_next H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have roomHead : H.next+2<2^q := by simp only [List.length_cons,Nat.mul_add] at room; omega
    have later := ih (transfer H p dim roomHead t).heap (transfer H p dim roomHead t).value
      (by simp only [List.length_cons,Nat.mul_add] at room; omega)
    dsimp only [run]
    simp only [List.length_cons,Nat.mul_add]
    omega

theorem run_words {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) :
    (run dim ts H p room).heap.allocatedWords≤H.allocatedWords+ts.length*(3*n+4) := by
  induction ts generalizing H p with
  | nil => dsimp only [run,List.length_nil]; omega
  | cons t ts ih =>
    have h := transfer_words H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have hn := transfer_next H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have roomHead : H.next+2<2^q := by simp only [List.length_cons,Nat.mul_add] at room; omega
    have later := ih (transfer H p dim roomHead t).heap (transfer H p dim roomHead t).value
      (by simp only [List.length_cons,Nat.mul_add] at room; omega)
    dsimp only [run]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add] at later ⊢
    omega

theorem run_cost {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) :
    (run dim ts H p room).bitOperations≤(ts.length*(24*n+56)+1)*fee q := by
  induction ts generalizing H p with
  | nil => dsimp only [run,List.length_nil]; omega
  | cons t ts ih =>
    have h := transfer_cost H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have hn := transfer_next H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have roomHead : H.next+2<2^q := by simp only [List.length_cons,Nat.mul_add] at room; omega
    have later := ih (transfer H p dim roomHead t).heap (transfer H p dim roomHead t).value
      (by simp only [List.length_cons,Nat.mul_add] at room; omega)
    dsimp only [run]
    simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at h later ⊢
    omega

theorem run_extension {q n : Nat} (dim : Dimension q n) (ts : List (Transfer q n)) (H : Heap q) (p : Matrices q)
    (room : H.next+2*ts.length<2^q) : Extension H (run dim ts H p room).heap := by
  induction ts generalizing H p with
  | nil => exact extension_refl H
  | cons t ts ih =>
    have h := transfer_extension H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    have hn := transfer_next H p dim (show H.next+2<2^q by simp only [List.length_cons,Nat.mul_add] at room; omega) t
    exact extension_trans h (ih (transfer H p dim _ t).heap (transfer H p dim _ t).value
      (by simp only [List.length_cons,Nat.mul_add] at room; omega))

end Storage
end Ohlc
