import WitnessSchedule.ScheduleCore
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 420000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit MatrixStore
attribute [local irreducible] joinRecord identityRecord

def powerIdentity {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (base : RootWords q) (t : Nat)
    (p : Pool n) (r : Roots n) (M : Nat)
    (pd : DirRep H large sp dim dir p) (br : RootRep H dim base r) (one : r.count=1)
    (bound : MatrixBound M r.matrix) (data : t*M<2^q) (tw : t<2^q)
    (nz : t=0) (room : H.next+slots t*stepSpan n<2^q) :
    RunResult H large sp dim (Witness.power p r t) (t*M) (slots t) := by
    have room0 : H.next+stepSpan n<2^q := by rwa [nz,slots_zero,Nat.one_mul] at room
    let out := identityRecord H large sp dim dir room0 pd.small
    have ok := identity_step H large sp dim dir room0 p pd
    let result : Action q (Current q) := ⟨out.value,out.heap,out.bitOperations+8*fee q⟩
    have val : MatrixBound 0 (installIdentity p).roots.matrix := by
      rw [identity_install_matrix,←Total.identity_work_value]
      exact identity_bounded n
    have cost : out.bitOperations+8*fee q≤powerFee n q :=
      Nat.le_trans (Nat.add_le_add_right ok.cost _) (zero_overhead n q)
    rw [nz,slots_zero,Nat.zero_mul,Witness.power,dif_pos rfl]
    exact ⟨result,ok.dir,ok.root,val,ok.frame,by simpa only [Nat.one_mul] using ok.next,
      by simpa only [Nat.one_mul] using ok.words,by simpa only [Nat.one_mul] using cost⟩

def powerFinish {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (dir : Directory q) (base : RootWords q) (t : Nat)
    (p : Pool n) (r : Roots n) (M : Nat)
    (pd : DirRep H large sp dim dir p) (br : RootRep H dim base r) (one : r.count=1)
    (bound : MatrixBound M r.matrix) (data : t*M<2^q) (tw : t<2^q)
    (nz : t≠0) (cut : BitWork (Nat×Nat)) (cutEq : cut=splitBits t)
    (half : RunResult H large sp dim (Witness.power p r cut.value.1) (cut.value.1*M) (slots cut.value.1))
    (room : H.next+slots t*stepSpan n<2^q) :
    RunResult H large sp dim (Witness.power p r t) (t*M) (slots t) := by
    let m := cut.value.1
    have mval : m=t/2 := by rw [show m=cut.value.1 from rfl,cutEq]; rfl
    let h := half.out
    let spec := Witness.power p r m
    have hc : spec.roots.count=m := by rw [power_count,one,Nat.mul_one]
    have twice : m+m≤t := by rw [mval]; omega
    have sd : m*M+m*M<2^q := by
      rw [←Nat.add_mul]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right M twice) data
    have sqRoom : h.heap.next+2*stepSpan n<2^q := by
      apply square_room q n t H.next h.heap.next nz room
      rw [←mval]
      exact half.ok.next
    have r0 : h.heap.next+stepSpan n<2^q := by omega
    have cnt : h.value.root.count.val+h.value.root.count.val<2^q := by
      apply count_word half.ok.root half.ok.root
      rw [hc]
      omega
    let fits := join_fits h.heap dim h.value.root h.value.root spec.roots spec.roots
      half.ok.root half.ok.root half.ok.bound half.ok.bound sd
    let sq := joinRecord h.heap large sp dim h.value.dir h.value.root h.value.root r0 half.ok.dir.small cnt fits
    let sqSpec := multiply spec.pool spec.roots spec.roots
    have sqOK : StepOK h.heap large sp dim sq sqSpec :=
      join_step h.heap large sp dim h.value.dir h.value.root h.value.root r0 cnt spec.pool spec.roots spec.roots
        half.ok.dir half.ok.root half.ok.root fits
    have sc : sqSpec.roots.count=m+m := by rw [multiply_count,hc]
    have sb : MatrixBound (m*M+m*M) sqSpec.roots.matrix := by
      rw [multiply_matrix]
      exact mul_matrix_bound _ _ half.ok.bound half.ok.bound
    have eqSlots : slots t=slots m+2 := by rw [mval]; exact slots_step t nz
    have splitCost : cut.bitOperations≤2*fee q := by
      rw [cutEq]
      exact split_bound q t (by cases q with | zero => simp at large | succ q => omega) tw
    have joinedCost : sq.bitOperations+cut.bitOperations+32*fee q≤2*powerFee n q := by
      have := overhead_limit n q
      have b := sqOK.cost
      omega
    if even : cut.value.2=0 then
      have eq : m+m=t := by
        have e : t%2=0 := by rw [cutEq] at even; exact even
        rw [mval]; omega
      let result : Action q (Current q) :=
        ⟨sq.value,sq.heap,h.bitOperations+sq.bitOperations+cut.bitOperations+32*fee q⟩
      have powEq : Witness.power p r t=sqSpec := by
        rw [Witness.power,dif_neg nz]
        have e : t%2=0 := by rw [cutEq] at even; exact even
        dsimp only [sqSpec,spec]
        rw [mval]
        exact if_pos e
      have mg : m*M+m*M=t*M := by rw [←Nat.add_mul,eq]
      have ext := extension_trans half.ok.frame sqOK.frame
      have nt : h.heap.next≤H.next+slots m*stepSpan n := half.ok.next
      have ns := sqOK.next
      have wt : h.heap.allocatedWords≤H.allocatedWords+slots m*stepWords n := half.ok.words
      have ws := sqOK.words
      rw [powEq,eqSlots]
      refine ⟨result,sqOK.dir,sqOK.root,by rw [←mg]; exact sb,ext,?_,?_,?_⟩
      · change sq.heap.next≤_
        rw [Nat.add_mul]
        omega
      · change sq.heap.allocatedWords≤_
        rw [Nat.add_mul]
        omega
      · have hh : h.bitOperations≤slots m*powerFee n q := half.ok.cost
        have bound' : sq.bitOperations+(cut.bitOperations+32*fee q)≤2*powerFee n q := by omega
        change h.bitOperations+sq.bitOperations+cut.bitOperations+32*fee q≤_
        simpa only [Nat.add_assoc] using combine_bound _ _ _ _ _ hh bound'
    else
      have eq : m+m+1=t := by
        have e : t%2≠0 := by rw [cutEq] at even; exact even
        rw [mval]; omega
      have rt : sq.heap.next+stepSpan n<2^q := by
        have ns := sqOK.next
        omega
      have bc : RootRep sq.heap dim base r :=
        root_rep_frame (extension_trans half.ok.frame sqOK.frame) dim base r br
      have count : sq.value.root.count.val+base.count.val<2^q := by
        apply count_word sqOK.root bc
        rwa [sc,one,eq]
      have mg : m*M+m*M+M=t*M := by
        calc
          m*M+m*M+M=(m+m+1)*M := by simp [Nat.add_mul]
          _=t*M := by rw [eq]
      have margin : m*M+m*M+M<2^q := by rwa [mg]
      let fits' := join_fits sq.heap dim sq.value.root base sqSpec.roots r sqOK.root bc sb bound margin
      let last := joinRecord sq.heap large sp dim sq.value.dir sq.value.root base rt sqOK.dir.small count fits'
      let lastSpec := multiply sqSpec.pool sqSpec.roots r
      have lastOK : StepOK sq.heap large sp dim last lastSpec :=
        join_step sq.heap large sp dim sq.value.dir sq.value.root base rt count sqSpec.pool sqSpec.roots r
          sqOK.dir sqOK.root bc fits'
      have powEq : Witness.power p r t=lastSpec := by
        rw [Witness.power,dif_neg nz]
        have e : t%2≠0 := by rw [cutEq] at even; exact even
        dsimp only [lastSpec,sqSpec,spec]
        rw [mval]
        exact if_neg e
      have mb : MatrixBound (t*M) lastSpec.roots.matrix := by
        rw [←mg,multiply_matrix]
        exact mul_matrix_bound _ _ sb bound
      let result : Action q (Current q) :=
        ⟨last.value,last.heap,h.bitOperations+sq.bitOperations+last.bitOperations+cut.bitOperations+32*fee q⟩
      have ext := extension_trans (extension_trans half.ok.frame sqOK.frame) lastOK.frame
      have nt : h.heap.next≤H.next+slots m*stepSpan n := half.ok.next
      have ns := sqOK.next
      have nl := lastOK.next
      have wt : h.heap.allocatedWords≤H.allocatedWords+slots m*stepWords n := half.ok.words
      have ws := sqOK.words
      have wl := lastOK.words
      have lc : sq.bitOperations+last.bitOperations+cut.bitOperations+32*fee q≤2*powerFee n q := by
        have := overhead_limit n q
        have b := sqOK.cost
        have l := lastOK.cost
        omega
      rw [powEq,eqSlots]
      refine ⟨result,lastOK.dir,lastOK.root,mb,ext,?_,?_,?_⟩
      · change last.heap.next≤_
        rw [Nat.add_mul]
        omega
      · change last.heap.allocatedWords≤_
        rw [Nat.add_mul]
        omega
      · have hh : h.bitOperations≤slots m*powerFee n q := half.ok.cost
        have bound' : (sq.bitOperations+last.bitOperations)+(cut.bitOperations+32*fee q)≤2*powerFee n q := by omega
        change h.bitOperations+sq.bitOperations+last.bitOperations+cut.bitOperations+32*fee q≤_
        simpa only [Nat.add_assoc] using combine_bound _ _ _ _ _ hh bound'

end Ohlc.WitnessSchedule
