import StoredKeys.Cursor
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient

/-- A proof-only observation of a pull stream, including its charged final stop.
    No trace list is stored or consumed by nextKey. -/
inductive Emits {w n : Nat} (step : Cursor w → BitWork (Option (RefPacket w × Cursor w)))
    (d : Nat) : Cursor w → List (Ref n) → Cursor w → Nat → Prop where
  | stop (k : Cursor w) (h : (step k).value=none) :
      Emits step d k [] k (step k).bitOperations
  | push (k k' last : Cursor w) (p : RefPacket w) (r : Ref n) (rs : List (Ref n)) (cost : Nat)
      (h : (step k).value=some (p,k')) (decoded : decodeRef n d p=some r)
      (tail : Emits step d k' rs last cost) :
      Emits step d k (r::rs) last ((step k).bitOperations+cost)

theorem stream_suffix {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (r : Fin n → Nat)
    (rep : IndexRep H large dim ptr (sortRank r (List.finRange n))) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w)
    (k : Cursor w) (hk : k.val≤extent n d.val) :
    let step := nextKey H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos d keySpace wire cursorSpace
    let last : Cursor w := ⟨extent n d.val,cursorSpace⟩
    let F := fee (parserWidth w)
    ∃ cost, Emits step d.val k ((keysFor r d.val).drop k.val) last cost ∧
      cost≤(extent n d.val-k.val)*(14*n*fee q+96*F)+32*F := by
  let len := extent n d.val
  let B := 14*n*fee q+96*fee (parserWidth w)
  let step := nextKey H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos d keySpace wire cursorSpace
  let last : Cursor w := ⟨len,cursorSpace⟩
  have seqLen : (keysFor r d.val).length=len := keys_for_length r _
  suffices main : ∀ fuel (k : Cursor w), k.val≤len → len-k.val=fuel →
      ∃ cost, Emits step d.val k ((keysFor r d.val).drop k.val) last cost ∧
        cost≤fuel*B+32*fee (parserWidth w) by
    exact main _ k hk rfl
  intro fuel
  induction fuel with
  | zero =>
    intro cur le eq
    have eqv : cur=last := Fin.ext (by dsimp only [last]; omega)
    subst cur
    rw [List.drop_eq_nil_of_le (Nat.le_of_eq seqLen)]
    have stop : (step last).value=none :=
      (next_key_stops H large dim ptr _ pos d keySpace wire cursorSpace last).mpr (Nat.le_refl _)
    have cost : (step last).bitOperations=32*fee (parserWidth w) := by
      unfold step nextKey
      rw [dif_neg (Nat.lt_irrefl _)]
    exact ⟨_,.stop last stop,by simp [cost]⟩
  | succ fuel ih =>
    intro cur le eq
    have curSmall : cur.val<len := by omega
    obtain ⟨pkt,nxt,key,head,atKey,dec,next,_,_⟩ :=
      next_key_exact H large dim ptr r rep pos d keySpace wire cursorSpace cur curSmall
    obtain ⟨later,tail,laterCost⟩ := ih nxt (by omega) (by omega)
    obtain ⟨idx,keyEq⟩ := List.getElem?_eq_some_iff.mp atKey
    have drop : (keysFor r d.val).drop cur.val=key::(keysFor r d.val).drop nxt.val := by
      rw [List.drop_eq_getElem_cons idx,keyEq,next]
    rw [drop]
    have headCost : (step cur).bitOperations≤B :=
      next_key_charge H large dim ptr _ pos d keySpace wire cursorSpace cur
    exact ⟨_,.push cur nxt last pkt key _ later head dec tail,by rw [Nat.succ_mul]; omega⟩

theorem stream_exact {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (rs : Vector Nat n)
    (rep : IndexRep H large dim ptr (sortRank (fun i : Fin n => rs[i]) (List.finRange n))) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (cursorSpace : extent n d.val<2^parserWidth w) :
    let step := nextKey H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos d keySpace wire cursorSpace
    let last : Cursor w := ⟨extent n d.val,cursorSpace⟩
    ∃ cost, Emits step d.val (zeroWord (parserWidth w)) (keysWork (parserWidth w) rs d.val).value last cost ∧
      cost≤extent n d.val*(14*n*fee q+96*fee (parserWidth w))+32*fee (parserWidth w) := by
  simp only [keys_work_value]
  simpa only [zeroWord,Fin.val_mk,List.drop_zero,Nat.sub_zero] using
    stream_suffix H large dim ptr (fun i : Fin n => rs[i]) rep pos d keySpace wire cursorSpace
      (zeroWord (parserWidth w)) (Nat.zero_le _)

theorem emitted_word_transfers {w n : Nat} (step : Cursor w → BitWork (Option (RefPacket w × Cursor w)))
    (d : Nat) (first last : Cursor w) (rs : List (Ref n)) (cost : Nat)
    (run : Emits step d first rs last cost)
    (transfer : ∀ k p next, (step k).value=some (p,next) → 5≤(step k).bitOperations) :
    5*rs.length≤cost := by
  induction run with
  | stop => simp
  | push k _ _ p _ rs _ eq _ _ ih =>
    have words := transfer k p _ eq
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

theorem next_key_packet_charge {q w n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (sorted : Valid H large dim ptr n) (pos : 0<n)
    (d : Word w) (keySpace : n<2^w) (wire : 12<2^w) (space : extent n d.val<2^parserWidth w)
    (k : Cursor w) (p : RefPacket w) (next : Cursor w)
    (emitted : (nextKey H large dim ptr sorted pos d keySpace wire space k).value=some (p,next)) :
    5≤(nextKey H large dim ptr sorted pos d keySpace wire space k).bitOperations := by
  unfold nextKey at emitted ⊢
  split at emitted
  · rename_i h
    rw [dif_pos h]
    dsimp only
    have one : 1≤fee (parserWidth w) := by
      have h : 1≤(parserWidth w+3)^2 := Nat.one_le_pow _ _ (by omega)
      unfold fee
      omega
    omega
  · cases emitted

end Ohlc.StoredKeys



