import Continuation.Readout
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

structure QueryRef (w : Nat) where
  header : QueryHeader w
  base : Nat
  ending : Nat

/-- Read the fixed header and the slice references. The payload stays in its
    original array until the consumer runs its already measured pool copy. -/
def readQuery {w : Nat} (H : Heap (parserWidth w)) (d : Bank (parserWidth w) 166)
    (cap : Nat) (ce : cap=2^w) (i : Fin 10) : BitWork (Option (QueryRef w)) :=
  let hs := readHeaders d cap ce 1 i.val (by have hi:=i.isLt;omega)
  match hs.value with
  | some [h] =>
    let offsets := queryOffsets H i
    ⟨some ⟨h,offsets.value.1,offsets.value.2⟩,hs.bitOperations+offsets.bitOperations+64*fee (parserWidth w)⟩
  | _ => ⟨none,hs.bitOperations+64*fee (parserWidth w)⟩

theorem read_query_header {w : Nat} (d : Bank (parserWidth w) 166) (cap : Nat)
    (ce : cap=2^w) (v : View w) (rep : DirectoryRep d v) (ten : v.headers.length=10)
    (i : Fin 10) :
    (readHeaders d cap ce 1 i.val (by have hi:=i.isLt;omega)).value=
      some [v.headers[i.val]'(by rw [ten];exact i.isLt)] := by
  let h := v.headers[i.val]'(by rw [ten];exact i.isLt)
  have room : 16+15*i.val+(headerFields h).length≤166 := by
    rw [header_fields_length]
    have hi:=i.isLt
    omega
  have hs := read_directory_fields_exact d cap ce (headerFields h) (16+15*i.val) room (by
    intro j
    have hl := header_fields_length h
    exact directory_header_fields d 0 v.headers rep.2 i.val (by rw [ten];exact i.isLt)
      ⟨j.val,by rw [←hl];exact j.isLt⟩ _ (by simp only [Nat.zero_add,Nat.add_assoc]))
  have hs15 : (readDirectoryFields d cap ce 15 (16+15*i.val) (by have hi:=i.isLt;omega)).value=some (headerFields h) := by
    simpa only [header_fields_length] using hs
  simp only [readHeaders,hs15,Option.bind_some,header_fields_roundtrip]
  rfl

theorem read_query_exact {w : Nat} (x : External w) (H : Heap (parserWidth w))
    (d : Bank (parserWidth w) 166) (cap : Nat) (ce : cap=2^w)
    (v : View w) (rep : DirectoryRep d v)
    (as : List (QueryImage w)) (headers : v.headers=as.map (·.hdr))
    (backed : Backed x H 1 16 as) (len : as.length=10) (i : Fin 10) :
    let a := as[i.val]'(by rw [len];exact i.isLt)
    ∃ s,(readQuery H d cap ce i).value=some ⟨a.hdr,s,advance s a.hdr⟩ ∧
      (readQuery H d cap ce i).bitOperations≤417*fee (parserWidth w) ∧
      advance s a.hdr≤x.words.size ∧
      ∀ j : Fin (22*a.cells.length), ∃ offset : Fin x.words.size,
        offset.val=s+15+j.val ∧
        (arrayWord x.words offset).value=
          (a.cells.flatMap slotFields)[j.val]'(by rw [payload_length];exact j.isLt) := by
  have ten : v.headers.length=10 := by rw [headers,List.length_map,len]
  have h := read_query_header d cap ce v rep ten i
  have hdr : v.headers[i.val]'(by rw [ten];exact i.isLt)=
      (as[i.val]'(by rw [len];exact i.isLt)).hdr := by
    have eq := congrArg (fun hs : List (QueryHeader w)=>hs[i.val]?) headers
    dsimp only at eq
    rwa [List.getElem?_map,List.getElem?_eq_getElem (by rw [ten];exact i.isLt),
      List.getElem?_eq_getElem (by rw [len];exact i.isLt),Option.map_some,Option.some.injEq] at eq
  obtain ⟨s,offsets,price,phys,ptr,payload⟩ := query_offsets_exact x H as backed len i
  have hc := read_headers_cost d cap ce 1 i.val (by have hi:=i.isLt;omega)
  dsimp only at offsets payload ⊢
  refine ⟨s,?_,?_,phys,payload⟩
  · simp only [readQuery,h,hdr,offsets]
  · simp only [readQuery,h,price]
    omega

end Ohlc.Continuation



