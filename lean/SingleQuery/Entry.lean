import SingleQuery.Counter
import SingleQuery.StoredInput
import SingleQuery.WidthBound
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore Continuation
attribute [local irreducible] globalWidth parserWidth evaluateHeader Continuation.readQuery

/-- Consume one bounded record. The configured capacity is a runtime scalar
    supplied by its measured producer; its identity proof is erased. -/
def evaluateRead (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (same : cap=2^(globalWidth I b+1)) (F : Nat) : BitWork (Option Weight) :=
  let r := Continuation.readQuery (w:=globalWidth I b+1) H d cap same i
  let fixed := r.bitOperations+64*F
  match r.value with
  | none => ⟨none,fixed⟩
  | some q =>
    if bounds : q.ending=advance q.base q.header ∧ q.ending≤x.words.size ∧
        22*headerCount q.header+2<cap then
      let out := evaluateHeader I b fit i x q.base q.header (bounds.1 ▸ bounds.2.1) (same ▸ bounds.2.2)
      ⟨out.value,fixed+out.bitOperations⟩
    else ⟨none,fixed⟩

theorem evaluate_read_exact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (x : External (globalWidth I b+1)) (H : Heap (parserWidth (globalWidth I b+1)))
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (cap : Nat) (same : cap=2^(globalWidth I b+1)) (F : Nat)
    (trust : BoundaryOK x) (base : Nat) (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) i x base a)
    (read : (Continuation.readQuery (w:=globalWidth I b+1) H d cap same i).value=
      some ⟨a.hdr,base,advance base a.hdr⟩) :
    (evaluateRead I b fit i x H d cap same F).value=(queryOne I b fit i x trust base a here).value := by
  have physical : advance base a.hdr≤x.words.size := physically_backed here
  have room := pool_space x trust base (headerCount a.hdr) physical
  have guard : advance base a.hdr=advance base a.hdr ∧ advance base a.hdr≤x.words.size ∧
      22*headerCount a.hdr+2<cap := ⟨rfl,physical,same.symm ▸ room⟩
  unfold evaluateRead
  dsimp only
  rw [read]
  dsimp only
  rw [dif_pos guard]
  change (evaluateHeader I b fit i x base a.hdr physical room).value=_
  exact congrArg BitWork.value (header_query_exact I b fit i x trust base a here physical room)

end Ohlc.SingleQuery



