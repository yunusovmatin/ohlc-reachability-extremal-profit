import Continuation.Operands
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- The consumer performs two measured reads on the manifest heap. The
    original header directory and payload remain under their original owners. -/
def queryOffsets {w : Nat} (H : Heap (parserWidth w)) (i : Fin 10) :
    BitWork (Nat × Nat) :=
  let out := readSlice H ⟨i.val+1,small_address w _ (by have h:=i.isLt;omega)⟩
  ⟨out.value,out.bitOperations+4*fee (parserWidth w)⟩

theorem backed_position {w : Nat} {x : External w} {H : Heap (parserWidth w)}
    {seg base : Nat} {as : List (QueryImage w)} (backed : Backed x H seg base as)
    (i : Fin as.length) :
    ∃ s p, p.val=seg+i.val ∧ SliceAt H p s (advance s as[i.val].hdr) ∧
      advance s as[i.val].hdr≤x.words.size ∧
      ∀ j : Fin (22*as[i.val].cells.length), ∃ offset : Fin x.words.size,
        offset.val=s+15+j.val ∧
        (arrayWord x.words offset).value=
          (as[i.val].cells.flatMap slotFields)[j.val]'(by rw [payload_length];exact j.isLt) := by
  induction backed with
  | done => exact Fin.elim0 i
  | step seg base a tail ptr same rec len bound fields next ih =>
    cases i using Fin.cases with
    | zero =>
      refine ⟨base,ptr,by simpa only [Nat.add_zero] using same,rec,bound,?_⟩
      intro j
      have ji:=j.isLt
      have jlen : j.val<22*a.cells.length := ji
      refine ⟨⟨base+15+j.val,by unfold advance at bound;rw [len] at jlen;omega⟩,rfl,?_⟩
      exact fields j
    | succ i =>
      obtain ⟨s,p,addr,cell,phys,payload⟩ := ih i
      exact ⟨s,p,by simp only [Fin.val_succ];omega,cell,phys,payload⟩

theorem query_offsets_exact {w : Nat} (x : External w) (H : Heap (parserWidth w))
    (as : List (QueryImage w)) (backed : Backed x H 1 16 as) (len : as.length=10) (i : Fin 10) :
    let a := as[i.val]'(by rw [len];exact i.isLt)
    ∃ s,(queryOffsets H i).value=(s,advance s a.hdr) ∧
      (queryOffsets H i).bitOperations=14*fee (parserWidth w) ∧
      advance s a.hdr≤x.words.size ∧
      (i.val+1<H.next) ∧
      ∀ j : Fin (22*a.cells.length), ∃ offset : Fin x.words.size,
        offset.val=s+15+j.val ∧
        (arrayWord x.words offset).value=
          (a.cells.flatMap slotFields)[j.val]'(by rw [payload_length];exact j.isLt) := by
  obtain ⟨s,p,addr,cell,phys,payload⟩ := backed_position backed
    ⟨i.val,by rw [len];exact i.isLt⟩
  change p.val=1+i.val at addr
  have same : (⟨i.val+1,small_address w _ (by have h:=i.isLt;omega)⟩ : Word (parserWidth w))=p :=
    Fin.ext (by simp only;omega)
  have r := read_slice_exact H p s _ cell
  dsimp only [queryOffsets]
  rw [same]
  exact ⟨s,r.1,by rw [r.2.1];omega,phys,(by rw [←Nat.add_comm 1 i.val,←addr];exact r.2.2.1),payload⟩

end Ohlc.Continuation



