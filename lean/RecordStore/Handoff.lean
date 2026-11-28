import RecordStore.Prefix
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

theorem encoded_output_fields {w q : Nat} (d : Bank q 166) (v : View w) (rep : DirectoryRep d v)
    (i : Fin 16) :
    (raw d ⟨i.val,by have h:=i.isLt;omega⟩).value.val=
      ((outputFields v.output)[i.val]'(by rw [output_fields_length];exact i.isLt)).val :=
  rep.1 i _ rfl

theorem directory_header_fields {w q : Nat} (d : Bank q 166) (start : Nat)
    (hs : List (QueryHeader w)) (rep : HeaderWords d start hs) (n : Nat) (hn : n<hs.length)
    (j : Fin 15) (i : Fin 166) (atField : i.val=16+15*(start+n)+j.val) :
    (raw d i).value.val=
      ((headerFields hs[n])[j.val]'(by rw [header_fields_length];exact j.isLt)).val := by
  induction hs generalizing start n with
  | nil => simp at hn
  | cons h hs ih =>
    cases n with
    | zero =>
      exact rep.1 j i (by simpa only [Nat.add_zero] using atField)
    | succ n =>
      exact ih (start+1) rep.2 n (by simpa using hn) (by omega)

def narrow {w q : Nat} (a : Word q) (cap : Nat) (ce : cap=2^w) : Option (Word w) :=
  if h : a.val<cap then some ⟨a.val,ce ▸ h⟩ else none

def readDirectoryFields {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w) :
    (k base : Nat) → base+k≤166 → BitWork (Option (List (Word w)))
  | 0,_,_ => ⟨some [],8*fee q⟩
  | k+1,base,within =>
    let a := raw d ⟨base,by omega⟩
    let fixed := a.bitOperations+12*fee q
    match narrow a.value cap ce with
    | none => ⟨none,fixed⟩
    | some x =>
      let tail := readDirectoryFields d cap ce k (base+1) (by omega)
      ⟨tail.value.map (x::·),fixed+tail.bitOperations⟩

theorem read_directory_fields_exact {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w)
    (xs : List (Word w)) (base : Nat) (within : base+xs.length≤166)
    (rep : ∀ j : Fin xs.length,
      (raw d ⟨base+j.val,by have h:=j.isLt;omega⟩).value.val=xs[j.val].val) :
    (readDirectoryFields d cap ce xs.length base within).value=some xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have h : (raw d ⟨base,by simp only [List.length_cons] at within;omega⟩).value.val=x.val := rep ⟨0,by simp⟩
    have good : (raw d ⟨base,by simp only [List.length_cons] at within;omega⟩).value.val<cap := by rw [h,ce];exact x.isLt
    have rr : ∀ j : Fin xs.length,
      (raw d ⟨base+1+j.val,by simp only [List.length_cons] at within;have l:=j.isLt;omega⟩).value.val=xs[j.val].val := by
      intro j
      have e := rep ⟨j.val+1,by have l:=j.isLt;simpa⟩
      simpa only [Nat.add_assoc,Nat.add_comm 1 j.val,List.getElem_cons_succ] using e
    have bx : base+1+xs.length≤166 := by simp only [List.length_cons] at within; omega
    have tt := ih (base+1) bx rr
    have n : narrow (raw d ⟨base,by omega⟩).value cap ce=some x := by
      unfold narrow
      rw [dif_pos good]
      exact congrArg some (Fin.ext h)
    simp only [List.length_cons,readDirectoryFields,n,tt,Option.map_some]

theorem read_directory_fields_cost {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w)
    (k base : Nat) (within : base+k≤166) :
    (readDirectoryFields d cap ce k base within).bitOperations≤(13*k+8)*fee q := by
  induction k generalizing base with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have r := ih (base+1) (by omega)
    rw [readDirectoryFields]
    dsimp only
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at r ⊢
    split <;> dsimp only [raw,readWord] <;> omega

def readHeaders {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w) :
    (n start : Nat) → start+n≤10 → BitWork (Option (List (QueryHeader w)))
  | 0,_,_ => ⟨some [],8*fee q⟩
  | n+1,start,bound =>
    let chunk := readDirectoryFields d cap ce 15 (16+15*start) (by omega)
    let fixed := chunk.bitOperations+128*fee q
    match chunk.value.bind headerOfFields with
    | none => ⟨none,fixed⟩
    | some h =>
      let tail := readHeaders d cap ce n (start+1) (by omega)
      ⟨tail.value.map (h::·),fixed+tail.bitOperations⟩

theorem read_headers_exact {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w)
    (hs : List (QueryHeader w)) (start : Nat) (bound : start+hs.length≤10)
    (rep : HeaderWords d start hs) :
    (readHeaders d cap ce hs.length start bound).value=some hs := by
  induction hs generalizing start with
  | nil => rfl
  | cons h hs ih =>
    have len := header_fields_length h
    have chunk := read_directory_fields_exact d cap ce (headerFields h) (16+15*start)
      (by rw [len];simp only [List.length_cons] at bound;omega)
      (fun j => rep.1 ⟨j.val,by rw [←len];exact j.isLt⟩ _ rfl)
    simp only [List.length_cons,readHeaders]
    simp only [len] at chunk
    rw [chunk,Option.bind_some,header_fields_roundtrip]
    dsimp only
    rw [ih (start+1) (by simp only [List.length_cons] at bound;omega) rep.2]
    rfl

def handoff {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w) : BitWork (Option (View w)) :=
  let out := readDirectoryFields d cap ce 16 0 (by decide)
  let fixed := out.bitOperations+128*fee q
  match out.value.bind outputOfFields with
  | none => ⟨none,fixed⟩
  | some packet =>
    let hs := readHeaders d cap ce 10 0 (by decide)
    ⟨hs.value.map (fun headers=>⟨packet,headers⟩),fixed+hs.bitOperations⟩

theorem handoff_exact {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w) (v : View w)
    (rep : DirectoryRep d v) (ten : v.headers.length=10) :
    (handoff d cap ce).value=some v := by
  have out := read_directory_fields_exact d cap ce (outputFields v.output) 0
    (by rw [output_fields_length];decide)
    (fun j => rep.1 ⟨j.val,by rw [←output_fields_length v.output];exact j.isLt⟩ _ (by simp))
  have hs := read_headers_exact d cap ce v.headers 0 (by omega) rep.2
  simp only [output_fields_length] at out
  simp only [ten] at hs
  simp only [handoff,out,Option.bind_some,output_fields_roundtrip,hs,Option.map_some]

theorem read_headers_cost {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w)
    (n start : Nat) (within : start+n≤10) :
    (readHeaders d cap ce n start within).bitOperations≤(331*n+8)*fee q := by
  induction n generalizing start with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have h := read_directory_fields_cost d cap ce 15 (16+15*start) (by omega)
    change _≤203*fee q at h
    have tail := ih (start+1) (by omega)
    rw [readHeaders]
    dsimp only
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one] at tail ⊢
    split <;> dsimp only <;> omega

theorem handoff_cost {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w) :
    (handoff d cap ce).bitOperations≤3662*fee q := by
  have out := read_directory_fields_cost d cap ce 16 0 (by decide)
  have hs := read_headers_cost d cap ce 10 0 (by decide)
  change _≤216*fee q at out
  change _≤3318*fee q at hs
  unfold handoff
  dsimp only
  split <;> dsimp only <;> omega

end Ohlc.RecordStore


