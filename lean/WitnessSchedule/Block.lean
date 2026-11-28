import WitnessSchedule.ScheduleCore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit MatrixStore
attribute [local irreducible] joinRecord

def blockSpec {n : Nat} (p : Pool n) (z u : Roots n) : Witness.State n :=
  let zu := multiply p z u
  multiply zu.pool zu.roots z

/-- The stored ZUZ block consists of exactly two storeProduct calls. -/
def blockRun {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (z u : RootWords q)
    (p : Pool n) (zs us : Roots n) (MZ MU : Nat)
    (pd : DirRep H large sp dim dir p)
    (zr : RootRep H dim z zs) (ur : RootRep H dim u us)
    (zc : zs.count=0) (uc : us.count=1)
    (zm : MatrixBound MZ zs.matrix) (um : MatrixBound MU us.matrix)
    (data : MZ+MU+MZ<2^q) (room : H.next+2*stepSpan n<2^q) :
    RunResult H large sp dim (blockSpec p zs us) (MZ+MU+MZ) 2 := by
  have r0 : H.next+stepSpan n<2^q := by omega
  have c0 : z.count.val+u.count.val<2^q := by
    apply count_word zr ur
    rw [zc,uc]
    omega
  let f0 := join_fits H dim z u zs us zr ur zm um (by omega)
  let a := joinRecord H large sp dim dir z u r0 pd.small c0 f0
  let m := multiply p zs us
  have aOK : StepOK H large sp dim a m :=
    join_step H large sp dim dir z u r0 c0 p zs us pd zr ur f0
  have ma : MatrixBound (MZ+MU) m.roots.matrix := by
    rw [multiply_matrix]
    exact mul_matrix_bound _ _ zm um
  have mc : m.roots.count=1 := by rw [multiply_count,zc,uc]
  have az : RootRep a.heap dim z zs := root_rep_frame aOK.frame dim z zs zr
  have r1 : a.heap.next+stepSpan n<2^q := by
    have h := aOK.next
    omega
  have c1 : a.value.root.count.val+z.count.val<2^q := by
    apply count_word aOK.root az
    rw [mc,zc]
    omega
  let f1 := join_fits a.heap dim a.value.root z m.roots zs aOK.root az ma zm data
  let b := joinRecord a.heap large sp dim a.value.dir a.value.root z r1 aOK.dir.small c1 f1
  let spec := multiply m.pool m.roots zs
  have bOK : StepOK a.heap large sp dim b spec :=
    join_step a.heap large sp dim a.value.dir a.value.root z r1 c1 m.pool m.roots zs
      aOK.dir aOK.root az f1
  have mb : MatrixBound (MZ+MU+MZ) spec.roots.matrix := by
    rw [multiply_matrix]
    exact mul_matrix_bound _ _ ma zm
  let out : Action q (Current q) := ⟨b.value,b.heap,a.bitOperations+b.bitOperations+16*fee q⟩
  refine ⟨out,⟨bOK.dir,bOK.root,mb,extension_trans aOK.frame bOK.frame,?_,?_,?_⟩⟩
  · have h := aOK.next
    have j := bOK.next
    change b.heap.next≤_
    omega
  · have h := aOK.words
    have j := bOK.words
    change b.heap.allocatedWords≤_
    omega
  · have h := aOK.cost
    have j := bOK.cost
    have k := overhead_limit n q
    change a.bitOperations+b.bitOperations+16*fee q≤_
    omega

theorem block_count {n : Nat} (p : Pool n) (z u : Roots n) (zc : z.count=0) (uc : u.count=1) :
    (blockSpec p z u).roots.count=1 := by
  unfold blockSpec
  rw [multiply_count,multiply_count,zc,uc]

end Ohlc.WitnessSchedule
