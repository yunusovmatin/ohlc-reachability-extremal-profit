import Continuation.Manifest
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- Each chronological record refers to the original array. The specification
    images occur only in this proposition, never in the executable manifest. -/
inductive Backed {w : Nat} (x : External w) (H : Heap (parserWidth w)) :
    Nat → Nat → List (QueryImage w) → Prop where
  | done (seg base : Nat) (atEnd : base=x.words.size) : Backed x H seg base []
  | step (seg base : Nat) (a : QueryImage w) (as : List (QueryImage w))
      (ptr : Word (parserWidth w)) (same : ptr.val=seg)
      (record : SliceAt H ptr base (advance base a.hdr))
      (length : a.cells.length=headerCount a.hdr)
      (bound : advance base a.hdr≤x.words.size)
      (payload : ∀ j : Fin (22*a.cells.length),
        x.words[base+15+j.val]'(by have h:=j.isLt;unfold advance at bound;omega)=
          (a.cells.flatMap slotFields)[j.val]'(by rw [payload_length];exact j.isLt))
      (tail : Backed x H (seg+1) (advance base a.hdr) as) :
      Backed x H seg base (a::as)

theorem slice_frame {w : Nat} (H J : Heap (parserWidth w)) (p : Word (parserWidth w)) (base next : Nat)
    (rep : SliceAt H p base next) (mon : H.next≤J.next)
    (mem : ∀ i,J.memory p i=H.memory p i) : SliceAt J p base next := by
  unfold SliceAt
  exact ⟨Nat.lt_of_lt_of_le rep.1 mon,(congrArg Fin.val (mem _)).trans rep.2.1,
    (congrArg Fin.val (mem _)).trans rep.2.2.1,(congrArg Fin.val (mem _)).trans rep.2.2.2⟩

theorem collect_frame {w : Nat} (x : External w) (cap : Nat) (ce : cap=2^w)
    (safe : boundaryCap x cap) {large : 12<2^w} {base : Nat}
    {ids : List (Fin 10)} {as : List (QueryImage w)}
    (frame : Frame large x.words.toList base ids as)
    (atBase : base≤x.words.size) (H : Heap (parserWidth w))
    (room : H.next+(as.map (·.hdr)).length≤11) :
    let r := collect x cap ce safe (as.map (·.hdr)) base atBase H room
    r.accepted=true ∧ Backed x r.heap H.next base as := by
  induction frame generalizing H with
  | done base endAt =>
    have ext := congrArg List.length endAt
    simp only [List.length_drop,Array.length_toList,List.length_nil] at ext
    have last : base=x.words.size := by omega
    exact ⟨by simp only [List.map_nil,collect,last,decide_true],.done _ _ last⟩
  | step base id ids a as rest parsed tail ih =>
    have phys := physically_backed (show ParsedHere large id x base a from ⟨rest,parsed⟩)
    have backed : advance base a.hdr≤x.words.size := phys
    have len := (query_header_facts large id _ rest a parsed).2
    simp only [List.map_cons,List.length_cons] at room
    have sz : x.words.size<2^w := by have e:=safe.2.2;rw [ce] at e;omega
    have rr : H.next+1<2^parserWidth w := by have e:=small_address w 11 (by decide);omega
    let p := putSlice H base (advance base a.hdr) (by omega) (by omega) rr
    have size := put_slice_size H base (advance base a.hdr) (by omega : base<2^w)
      (by omega : advance base a.hdr<2^w) rr
    have next : p.heap.next=H.next+1 := size.1
    have tr : p.heap.next+(as.map (·.hdr)).length≤11 := by omega
    let r := collect x cap ce safe (as.map (·.hdr)) (advance base a.hdr) backed p.heap tr
    have both := ih backed p.heap tr
    have hptr := put_slice_rep H base (advance base a.hdr) (by omega : base<2^w)
      (by omega : advance base a.hdr<2^w) rr
    have ptr : p.value.val=H.next := hptr.1
    have loc : SliceAt p.heap p.value base (advance base a.hdr) := hptr.2
    have rc := collect_counts x cap ce safe (as.map (·.hdr)) (advance base a.hdr) backed p.heap tr
    have rnext : r.heap.next=p.heap.next+r.doneCount := rc.2.2.1
    have old : ∀ i,r.heap.memory p.value i=p.heap.memory p.value i :=
      collect_preserves x cap ce safe (as.map (·.hdr)) (advance base a.hdr) backed p.heap tr p.value loc.1
    dsimp only
    simp only [List.map_cons,collect,dif_pos backed]
    change r.accepted=true ∧ Backed x r.heap H.next base (a::as)
    refine ⟨both.1,.step _ _ _ _ p.value ptr (slice_frame _ _ _ _ _ loc (by omega) old)
      len backed (fun j=>array_pool_slice x.words base large id a rest parsed j) ?_⟩
    rw [←next]
    exact both.2
end Ohlc.Continuation




