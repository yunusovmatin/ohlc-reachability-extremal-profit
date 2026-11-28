import RecordStore
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- The manifest owns only slice endpoints. The original array and the
    directory are separate immutable owners. Segment j+1 stores query j. -/
structure Manifest (w : Nat) where
  heap : Heap (parserWidth w)
  count : Nat
  cost : Nat

def boundaryCap {w : Nat} (x : External w) (cap : Nat) : Prop :=
  x.claim.segment.val=1 ∧ x.claim.length.val=x.words.size ∧ x.words.size+2<cap

instance {w : Nat} (x : External w) (cap : Nat) : Decidable (boundaryCap x cap) := by
  unfold boundaryCap
  infer_instance

theorem boundary_cap_exact {w : Nat} (x : External w) (cap : Nat) (ce : cap=2^w) :
    boundaryCap x cap ↔ BoundaryOK x := by
  subst cap
  exact ⟨fun h=>⟨h.1,h.2.1,h.2.1.symm ▸ h.2.2⟩,fun h=>⟨h.1,h.2.1,h.2.1 ▸ h.2.2⟩⟩

theorem wide_of_wire {w a : Nat} (ha : a<2^w) : a<2^parserWidth w :=
  Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (by unfold parserWidth;omega))

theorem small_address (w k : Nat) (small : k≤32) : k<2^parserWidth w := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 10≤parserWidth w by unfold parserWidth;omega)
  omega

/-- Each link occupies its own allocated four-word segment including tag
    and length. The two payload words are the current and next cursors. -/
def putSlice {w : Nat} (H : Heap (parserWidth w)) (base next : Nat)
    (lo : base<2^w) (hi : next<2^w) (room : H.next+1<2^parserWidth w) :
    Action (parserWidth w) (Word (parserWidth w)) :=
  allocate H (zeroWord _) 2 (small_address w 4 (by decide)) room fun i =>
    ⟨if i.val=0 then ⟨base,wide_of_wire lo⟩ else ⟨next,wide_of_wire hi⟩,4*fee (parserWidth w)⟩

theorem put_slice_charge {w : Nat} (H : Heap (parserWidth w)) (base next : Nat)
    (lo : base<2^w) (hi : next<2^w) (room : H.next+1<2^parserWidth w) :
    (putSlice H base next lo hi room).bitOperations≤17*fee (parserWidth w) := by
  have h := allocate_cost H (zeroWord _) 2 (small_address w 4 (by decide)) room
    (fun i => ⟨if i.val=0 then ⟨base,wide_of_wire lo⟩ else ⟨next,wide_of_wire hi⟩,4*fee (parserWidth w)⟩)
    (4*fee (parserWidth w)) (fun _=>Nat.le_refl _)
  change (putSlice H base next lo hi room).bitOperations≤_ at h
  omega

theorem put_slice_size {w : Nat} (H : Heap (parserWidth w)) (base next : Nat)
    (lo : base<2^w) (hi : next<2^w) (room : H.next+1<2^parserWidth w) :
    let r := putSlice H base next lo hi room
    r.heap.next=H.next+1 ∧ r.heap.allocatedWords=H.allocatedWords+4 := by
  simp only [putSlice,allocate_next,allocate_words]
  exact ⟨trivial,trivial⟩

def SliceAt {w : Nat} (H : Heap (parserWidth w)) (seg : Word (parserWidth w))
    (base next : Nat) : Prop :=
  seg.val<H.next ∧ (H.memory seg ⟨1,small_address w 1 (by decide)⟩).val=2 ∧
    (H.memory seg ⟨2,small_address w 2 (by decide)⟩).val=base ∧
    (H.memory seg ⟨3,small_address w 3 (by decide)⟩).val=next

theorem put_slice_rep {w : Nat} (H : Heap (parserWidth w)) (base next : Nat)
    (lo : base<2^w) (hi : next<2^w) (room : H.next+1<2^parserWidth w) :
    let r := putSlice H base next lo hi room
    r.value.val=H.next ∧ SliceAt r.heap r.value base next := by
  unfold putSlice SliceAt
  dsimp only
  refine ⟨allocate_id _ _ _ _ _ _, ?_, allocate_length _ _ _ _ _ _, ?_, ?_⟩
  · rw [allocate_id,allocate_next]; omega
  · exact congrArg Fin.val (allocate_payload _ _ _ _ _ _ (0 : Fin 2))
  · exact congrArg Fin.val (allocate_payload _ _ _ _ _ _ (1 : Fin 2))

theorem put_slice_preserves {w : Nat} (H : Heap (parserWidth w)) (base next : Nat)
    (lo : base<2^w) (hi : next<2^w) (room : H.next+1<2^parserWidth w)
    (seg : Word (parserWidth w)) (live : seg.val<H.next) (i : Word (parserWidth w)) :
    (putSlice H base next lo hi room).heap.memory seg i=H.memory seg i :=
  allocate_frame _ _ _ _ _ _ seg live i

/-- Lookup requires an allocated segment and its two-word representation.
    The caller obtains those premises from manifest construction. -/
def readSlice {w : Nat} (H : Heap (parserWidth w)) (seg : Word (parserWidth w)) :
    BitWork (Nat × Nat) :=
  let a := readWord H seg ⟨2,small_address w 2 (by decide)⟩
  let b := readWord H seg ⟨3,small_address w 3 (by decide)⟩
  ⟨(a.value.val,b.value.val),a.bitOperations+b.bitOperations+8*fee (parserWidth w)⟩

theorem read_slice_exact {w : Nat} (H : Heap (parserWidth w)) (seg : Word (parserWidth w)) (base next : Nat)
    (rep : SliceAt H seg base next) :
    (readSlice H seg).value=(base,next) ∧ (readSlice H seg).bitOperations=10*fee (parserWidth w) ∧
    seg.val<H.next ∧ 3<2+(H.memory seg ⟨1,small_address w 1 (by decide)⟩).val := by
  refine ⟨Prod.ext rep.2.2.1 rep.2.2.2,?_,rep.1,?_⟩
  · simp only [readSlice,readWord];omega
  · rw [rep.2.1]; decide

end Ohlc.Continuation




