import Continuation.Slices
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

structure Steps (w : Nat) where
  heap : Heap (parserWidth w)
  doneCount : Nat
  accepted : Bool
  bitOperations : Nat

def collect {w : Nat} (x : External w) (cap : Nat) (ce : cap=2^w) (safe : boundaryCap x cap) :
    (hs : List (QueryHeader w)) → (base : Nat) → base≤x.words.size →
    (H : Heap (parserWidth w)) → H.next+hs.length≤11 → Steps w
  | [],base,_,H,_ => ⟨H,0,decide (base=x.words.size),24*fee (parserWidth w)⟩
  | hdr::hs,base,atBase,H,room =>
    let next := advance base hdr
    if backed : next≤x.words.size then
      let sizeFit : x.words.size<2^w := by have h:=safe.2.2;rw [ce] at h;omega
      let added := putSlice H base next (by omega) (by omega) (by
        have small := small_address w 11 (by decide)
        simp only [List.length_cons] at room
        omega)
      let r := collect x cap ce safe hs next backed added.heap (by
        have ee : added.heap.next=H.next+1 ∧ added.heap.allocatedWords=H.allocatedWords+4 := by exact put_slice_size H base next (by omega) (by omega) (by
          have small := small_address w 11 (by decide)
          simp only [List.length_cons] at room
          omega)
        have e := ee.1
        simp only [List.length_cons] at room
        omega)
      ⟨r.heap,r.doneCount+1,r.accepted,added.bitOperations+r.bitOperations+64*fee (parserWidth w)⟩
    else ⟨H,0,false,64*fee (parserWidth w)⟩

theorem collect_counts {w : Nat} (x : External w) (cap : Nat) (ce : cap=2^w) (safe : boundaryCap x cap)
    (hs : List (QueryHeader w)) (base : Nat) (atBase : base≤x.words.size)
    (H : Heap (parserWidth w)) (room : H.next+hs.length≤11) :
    let r := collect x cap ce safe hs base atBase H room
    r.doneCount≤hs.length ∧ (r.accepted=true → r.doneCount=hs.length) ∧
    r.heap.next=H.next+r.doneCount ∧
    r.heap.allocatedWords=H.allocatedWords+4*r.doneCount ∧
    r.bitOperations≤(81*hs.length+24)*fee (parserWidth w) := by
  induction hs generalizing base H with
  | nil => simp [collect]
  | cons h hs ih =>
    dsimp only
    rw [collect]
    dsimp only
    split
    · rename_i backed
      have sizeFit : x.words.size<2^w := by have h:=safe.2.2;rw [ce] at h;omega
      have rroom : H.next+1<2^parserWidth w := by
        have small := small_address w 11 (by decide)
        simp only [List.length_cons] at room
        omega
      let added := putSlice H base (advance base h) (by omega) (by omega) rroom
      have next := put_slice_size H base (advance base h) (by omega : base<2^w)
        (by omega : advance base h<2^w) rroom
      change added.heap.next=H.next+1 ∧ added.heap.allocatedWords=H.allocatedWords+4 at next
      have work := put_slice_charge H base (advance base h) (by omega : base<2^w)
        (by omega : advance base h<2^w) rroom
      change added.bitOperations≤_ at work
      have tailRoom : added.heap.next+hs.length≤11 := by simp only [List.length_cons] at room; omega
      let r := collect x cap ce safe hs (advance base h) backed added.heap tailRoom
      obtain ⟨cnt,all,nextPtr,words,workTail⟩ := ih (advance base h) backed added.heap tailRoom
      change r.doneCount≤_ at cnt
      change r.accepted=true → r.doneCount=hs.length at all
      change r.heap.next=added.heap.next+r.doneCount at nextPtr
      change r.heap.allocatedWords=added.heap.allocatedWords+4*r.doneCount at words
      change r.bitOperations≤_ at workTail
      change r.doneCount+1≤(h::hs).length ∧ (r.accepted=true → r.doneCount+1=(h::hs).length) ∧
        r.heap.next=H.next+(r.doneCount+1) ∧
        r.heap.allocatedWords=H.allocatedWords+4*(r.doneCount+1) ∧
        added.bitOperations+r.bitOperations+64*fee _≤_
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one,Nat.add_mul]
      refine ⟨by omega,fun pass=>by rw [all pass],by omega,by omega,?_⟩
      simp only [Nat.add_mul] at workTail
      omega
    · dsimp only
      simp only [List.length_cons,Nat.add_zero,Nat.mul_zero]
      refine ⟨Nat.zero_le _,(by intro bad; cases bad),trivial,trivial,?_⟩
      exact Nat.mul_le_mul_right _ (by omega)

theorem collect_preserves {w : Nat} (x : External w) (cap : Nat) (ce : cap=2^w) (safe : boundaryCap x cap)
    (hs : List (QueryHeader w)) (base : Nat) (atBase : base≤x.words.size)
    (H : Heap (parserWidth w)) (room : H.next+hs.length≤11)
    (p : Word (parserWidth w)) (live : p.val<H.next) (i : Word (parserWidth w)) :
    (collect x cap ce safe hs base atBase H room).heap.memory p i=H.memory p i := by
  induction hs generalizing base H with
  | nil => rfl
  | cons h hs ih =>
    rw [collect]
    dsimp only
    split
    · rename_i backed
      have sz : x.words.size<2^w := by have h:=safe.2.2;rw [ce] at h;omega
      have rr : H.next+1<2^parserWidth w := by
        have small := small_address w 11 (by decide)
        simp only [List.length_cons] at room
        omega
      let a := putSlice H base (advance base h) (by omega) (by omega) rr
      have rep := put_slice_size H base (advance base h) (by omega : base<2^w)
        (by omega : advance base h<2^w) rr
      have l : p.val<a.heap.next := by have e := rep.1; change a.heap.next=H.next+1 at e;omega
      change (collect x cap ce safe hs (advance base h) backed a.heap _).heap.memory p i=_
      rw [ih (advance base h) backed a.heap _ l]
      exact put_slice_preserves H base (advance base h) _ _ rr p live i
    · rfl

end Ohlc.Continuation






