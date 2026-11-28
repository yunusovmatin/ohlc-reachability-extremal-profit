import WitnessSchedule.Block
import WitnessSchedule.Power
set_option autoImplicit false
namespace Ohlc.WitnessSchedule
open Weighted Tropical Witness Storage Bit MatrixStore

def continuationSpec {n : Nat} (p : Pool n) (z u : Roots n) (t : Nat) : Witness.State n :=
  let block := blockSpec p z u
  Witness.power block.pool block.roots t

/-- The directory and base reference are the only retained run-time product state. -/
def continueRun {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (z u : RootWords q) (t : Nat)
    (p : Pool n) (zs us : Roots n) (MZ MU : Nat)
    (pd : DirRep H large sp dim dir p)
    (zr : RootRep H dim z zs) (ur : RootRep H dim u us)
    (zc : zs.count=0) (uc : us.count=1)
    (zm : MatrixBound MZ zs.matrix) (um : MatrixBound MU us.matrix)
    (data : (t+1)*(MZ+MU+MZ)<2^q) (tw : t<2^q)
    (room : H.next+(slots t+2)*stepSpan n<2^q) :
    RunResult H large sp dim (continuationSpec p zs us t) (t*(MZ+MU+MZ)) (slots t+2) := by
  have db : MZ+MU+MZ<2^q := Nat.lt_of_le_of_lt
    (Nat.le_mul_of_pos_left _ (by omega)) data
  have dp : t*(MZ+MU+MZ)<2^q := Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) data
  have room0 : H.next+2*stepSpan n<2^q := by rw [Nat.add_mul] at room; omega
  let b := blockRun H large sp dim dir z u p zs us MZ MU pd zr ur zc uc zm um db room0
  have room1 : b.out.heap.next+slots t*stepSpan n<2^q := by
    have h := b.ok.next
    rw [Nat.add_mul] at room
    omega
  let w := powerRun b.out.heap large sp dim b.out.value.dir b.out.value.root t
    (blockSpec p zs us).pool (blockSpec p zs us).roots (MZ+MU+MZ) b.ok.dir b.ok.root
    (block_count p zs us zc uc) b.ok.bound dp tw room1
  let out : Action q (Current q) := ⟨w.out.value,w.out.heap,b.out.bitOperations+w.out.bitOperations⟩
  refine ⟨out,⟨w.ok.dir,w.ok.root,w.ok.bound,extension_trans b.ok.frame w.ok.frame,?_,?_,?_⟩⟩
  · rw [Nat.add_mul]
    change w.out.heap.next≤_
    have h := b.ok.next
    have j := w.ok.next
    omega
  · rw [Nat.add_mul]
    change w.out.heap.allocatedWords≤_
    have h := b.ok.words
    have j := w.ok.words
    omega
  · rw [Nat.add_mul]
    change b.out.bitOperations+w.out.bitOperations≤_
    have h := b.ok.cost
    have j := w.ok.cost
    omega

end Ohlc.WitnessSchedule
