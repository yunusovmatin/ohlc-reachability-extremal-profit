import StoredKeys.Emit
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient

abbrev Cursor (w : Nat) := Word (parserWidth w)

def validField {w n d : Nat} (dw : Word w) (eq : dw.val=d)
    (r : Ref n) (ok : InStages d r) : RefFits w r := by
  subst d
  cases r with
  | inl _ => trivial
  | inr x =>
    rcases x with ⟨s,i,j⟩
    exact Nat.lt_trans ok dw.isLt

/-- The result is at most five fixed-width words. The heap is read-only. -/
def nextKey {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (sorted : Valid H large dim ptr n) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w)
    (k : Cursor w) : BitWork (Option (RefPacket w × Cursor w)) :=
  if small : k.val<extent n d.val then
    let r := keyAt H large dim ptr sorted pos d.val k.val small (parserWidth w)
    let allowed := key_at_stage H large dim ptr sorted pos d.val k.val small (parserWidth w)
    let packet := encodeRef wire keySpace r.value (validField d rfl r.value allowed)
    let next : Cursor w := ⟨k.val+1,by have h := Nat.succ_le_of_lt small; omega⟩
    ⟨some (packet,next),r.bitOperations+64*fee (parserWidth w)⟩
  else ⟨none,32*fee (parserWidth w)⟩

theorem next_key_stops {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (sorted : Valid H large dim ptr n) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w)
    (k : Cursor w) :
    (nextKey H large dim ptr sorted pos d keySpace wire cursorSpace k).value=none ↔ extent n d.val≤k.val := by
  unfold nextKey
  split
  · rename_i h
    simp [Nat.not_le_of_gt h]
  · rename_i h
    simp [Nat.le_of_not_gt h]

theorem next_key_charge {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (sorted : Valid H large dim ptr n) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w)
    (k : Cursor w) :
    (nextKey H large dim ptr sorted pos d keySpace wire cursorSpace k).bitOperations≤
      14*n*fee q+96*fee (parserWidth w) := by
  unfold nextKey
  split
  · rename_i h
    have b := key_at_charge H large dim ptr sorted pos d.val k.val h (parserWidth w)
    dsimp only
    omega
  · dsimp only
    omega

theorem next_key_exact {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (r : Fin n → Nat)
    (rep : IndexRep H large dim ptr (sortRank r (List.finRange n))) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w)
    (k : Cursor w) (small : k.val<extent n d.val) :
    ∃ packet after key,
      (nextKey H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos d keySpace wire cursorSpace k).value=
        some (packet,after) ∧
      (keysFor r d.val)[k.val]?=some key ∧ decodeRef n d.val packet=some key ∧
      after.val=k.val+1 ∧ RefFits w key ∧ InStages d.val key := by
  let valid : Valid H large dim ptr n := ⟨_,by simp [sort_length],rep⟩
  let key := (keyAt H large dim ptr valid pos d.val k.val small (parserWidth w)).value
  have ok : InStages d.val key := key_at_stage H large dim ptr valid pos d.val k.val small _
  let fit := validField d rfl key ok
  let packet := encodeRef wire keySpace key fit
  let after : Cursor w := ⟨k.val+1,by omega⟩
  refine ⟨packet,after,key,?_,key_at_exact H large dim ptr r rep pos _ _ small _,?_,rfl,fit,ok⟩
  · simp only [nextKey,dif_pos small]
    rfl
  · exact decode_encode_ref wire keySpace key fit d.val ok

end Ohlc.StoredKeys

