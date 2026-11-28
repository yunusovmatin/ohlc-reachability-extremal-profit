import RecordStore.Headers
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def sourceFields {w : Nat} (x : Array (Word w)) (k base : Nat)
    (h : base+k≤x.size) (i : Fin k) : Word w :=
  x[base+i.val]'(by have z:=i.isLt;omega)

theorem source_field_list {w : Nat} (x : Array (Word w)) (k base : Nat) (h : base+k≤x.size) :
    (readBlock x k base h).value=List.ofFn (sourceFields x k base h) := by
  rw [read_block_value]
  apply List.ext_getElem
  · rw [List.length_take,List.length_drop,Array.length_toList,List.length_ofFn,Nat.min_eq_left (by omega)]
  · intro i a b
    simp only [List.getElem_take,List.getElem_drop,Array.getElem_toList,List.getElem_ofFn,sourceFields]

def directorySpace (w : Nat) : 166+2<2^parserWidth w := by
  have h := Nat.pow_le_pow_right (show 0<2 by decide) (show 10≤parserWidth w by unfold parserWidth;omega)
  omega

def initialDirectory (w : Nat) : BitWork (Bank (parserWidth w) 166) :=
  let space := directorySpace w
  let out := allocate (emptyHeap (parserWidth w)) (zeroWord _) 166 space
    (by have e := space; change 2<_; omega) (fun _ => ⟨zeroWord _,fee (parserWidth w)⟩)
  ⟨⟨out.heap,out.value,space,by
      dsimp only [out]; rw [allocate_id,allocate_next]; omega,
    by dsimp only [out]; exact allocate_length _ _ _ _ _ _⟩,out.bitOperations+8*fee (parserWidth w)⟩

theorem initial_directory_cost (w : Nat) :
    (initialDirectory w).bitOperations≤511*fee (parserWidth w) := by
  have h := allocate_cost (emptyHeap (parserWidth w)) (zeroWord _) 166 (directorySpace w)
    (by have e := directorySpace w; change 2<_;omega)
    (fun _ => ⟨zeroWord _,fee (parserWidth w)⟩) (fee (parserWidth w)) (fun _=>Nat.le_refl _)
  unfold initialDirectory
  dsimp only
  rw [←show 3*fee (parserWidth w)=fee (parserWidth w)+2*fee (parserWidth w) by omega] at h
  rw [←Nat.mul_assoc] at h
  omega

theorem initial_directory_words (w : Nat) : (initialDirectory w).value.heap.allocatedWords=168 := by
  simp only [initialDirectory,allocate_words,emptyHeap,Nat.zero_add]

/-- Copy only the addressed slice. The destination's metadata and all other
    cells remain valid. Scratch and directory are separate owners. -/
def copyInto {q k : Nat} (src : Bank q k) (dst : Bank q 166) (start : Nat)
    (extent : start+k≤166) : (n : Nat) → n≤k → BitWork (Bank q 166)
  | 0,_ => ⟨dst,4*fee q⟩
  | n+1,h =>
    let rest := copyInto src dst start extent n (by omega)
    let old := rest.value
    let v := raw src ⟨n,by omega⟩
    let atWord : Word q := ⟨start+n+2,by have a:=old.space;omega⟩
    let written := writeWord old.heap old.ptr atWord v.value
    let out : Bank q 166 := ⟨written.heap,old.ptr,old.space,old.live,by
      change ((putWord old.heap old.ptr atWord v.value).memory old.ptr ⟨1,by have e:=old.space;omega⟩).val = 166
      rw [put_other_offset old.heap old.ptr atWord v.value old.ptr ⟨1,by have e:=old.space;omega⟩ (by intro e; have z:=congrArg Fin.val e; change 1=start+n+2 at z; omega)]
      exact old.extent⟩
    ⟨out,rest.bitOperations+v.bitOperations+written.bitOperations+12*fee q⟩

theorem copy_into_cost {q k : Nat} (src : Bank q k) (dst : Bank q 166) (start : Nat)
    (extent : start+k≤166) (n : Nat) (h : n≤k) :
    (copyInto src dst start extent n h).bitOperations=(14*n+4)*fee q := by
  induction n with
  | zero => simp [copyInto]
  | succ n ih =>
    simp only [copyInto,ih (by omega),raw,readWord,writeWord,Nat.add_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem copy_into_owner {q k : Nat} (src : Bank q k) (dst : Bank q 166) (start : Nat)
    (extent : start+k≤166) (n : Nat) (h : n≤k) :
    let out := (copyInto src dst start extent n h).value
    out.ptr=dst.ptr ∧ out.heap.next=dst.heap.next ∧ out.heap.allocatedWords=dst.heap.allocatedWords := by
  induction n with
  | zero => exact ⟨rfl,rfl,rfl⟩
  | succ n ih => exact ih (by omega)

theorem copy_into_values {q k : Nat} (src : Bank q k) (dst : Bank q 166) (start : Nat)
    (extent : start+k≤166) (n : Nat) (h : n≤k) (i : Fin 166) :
    (raw (copyInto src dst start extent n h).value i).value =
      if inside : start≤i.val ∧ i.val<start+n then
        (raw src ⟨i.val-start,by omega⟩).value
      else (raw dst i).value := by
  induction n with
  | zero =>
    rw [dif_neg (by omega)]
    rfl
  | succ n ih =>
    have pred : n≤k := by omega
    let old := (copyInto src dst start extent n pred).value
    let j : Word q := ⟨start+n+2,by have b:=old.space;omega⟩
    let loc : Word q := ⟨i.val+2,by have b:=old.space;have il:=i.isLt;omega⟩
    let v := (raw src ⟨n,by omega⟩).value
    change (putWord old.heap old.ptr j v).memory old.ptr loc=_
    by_cases atEnd : i.val=start+n
    · have off : loc=j := Fin.ext (by exact congrArg (·+2) atEnd)
      rw [off,put_same,dif_pos (by omega)]
      have eqI : (⟨n,by omega⟩ : Fin k)=⟨i.val-start,by omega⟩ := Fin.ext (by dsimp only; omega)
      exact congrArg (fun j => (raw src j).value) eqI
    · have off : j≠loc := by
        intro eq
        have b := congrArg Fin.val eq
        change start+n+2=i.val+2 at b
        omega
      rw [put_other_offset old.heap old.ptr j v old.ptr loc off.symm]
      change (raw old i).value=_
      rw [ih pred]
      have same : (start≤i.val ∧ i.val<start+(n+1)) ↔ (start≤i.val ∧ i.val<start+n) := by omega
      split <;> rename_i s
      · rw [dif_pos (same.mpr s)]
      · rw [dif_neg (fun r=>s (same.mp r))]

end Ohlc.RecordStore



