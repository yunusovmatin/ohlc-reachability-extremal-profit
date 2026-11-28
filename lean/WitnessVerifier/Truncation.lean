import WitnessVerifier.ZeroSuffix
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.WitnessVerifier
open Storage Bit Arena WitnessCertificate

theorem write_forward_after {w : Nat} (seg : Word w) (H : Heap w) (k : Nat)
    (ws : List (Word w)) (room : k+ws.length<2^w) (off : Word w)
    (after : k+ws.length≤off.val) :
    (writeForward seg H k ws room).heap.memory seg off=H.memory seg off := by
  induction ws generalizing H k with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [writeForward]
    have bound : k+1+xs.length≤off.val := by simp only [List.length_cons] at after; omega
    rw [ih _ _ _ bound]
    apply put_other_offset
    intro same
    have e := congrArg Fin.val same
    simp only [List.length_cons] at after
    change off.val=k at e
    omega

theorem materialise_outside_zero {w : Nat} (large : 12<2^w) (ws : List (Word w))
    (room : ws.length+2<2^w) (off : Word w) (outside : ws.length+2≤off.val) :
    let a := materialise large ws room
    a.heap.memory a.value.segment off=zeroWord w := by
  unfold materialise
  dsimp only
  rw [write_forward_after _ _ _ _ _ _ (by omega)]
  unfold allocate
  dsimp only
  rw [fill_memory]
  rw [dif_neg (by intro h; exact (Nat.not_lt_of_ge outside) h.2.2)]
  have not1 : off≠(⟨1,by omega⟩ : Word w) := by
    intro h
    have e := congrArg Fin.val h
    change off.val=1 at e
    omega
  have not0 : off≠zeroWord w := by
    intro h
    have e := congrArg Fin.val h
    change off.val=0 at e
    omega
  simp only [writeWord,putWord,not1,not0,and_false,if_false,emptyHeap]

/-- Keep the genuine allocated segment and lie only in the caller's
    descriptor. The last claimed word is outside the allocation. -/
def extendedDescriptor {w : Nat} (large : 12<2^w) (ws : List (Word w))
    (room : ws.length+3<2^w) : Buffer w :=
  ⟨(materialise large ws (by omega)).value.segment,⟨ws.length+1,by omega⟩⟩

theorem truncated_zero_filled {w : Nat} (large : 12<2^w) (ws : List (Word w))
    (room : ws.length+3<2^w) :
    let h := (materialise large ws (by omega)).heap
    let b := extendedDescriptor large ws room
    h.allocatedWords=ws.length+2 ∧ h.allocatedWords<b.length.val+2 ∧
    (readBuffer h b).value=some (ws++[zeroWord w]) := by
  let a := materialise large ws (by omega)
  let b := extendedDescriptor large ws room
  obtain ⟨rep,_,alloc,_⟩ := materialise_rep large ws (by omega)
  change a.heap.allocatedWords=ws.length+2 ∧ a.heap.allocatedWords<b.length.val+2 ∧
    (readBuffer a.heap b).value=some _
  refine ⟨alloc,?_,?_⟩
  · rw [alloc]
    change ws.length+2<ws.length+1+2
    omega
  · apply read_buffer_exact
    refine ⟨rep.live,by simp [b,extendedDescriptor],by simp; omega,?_⟩
    intro i
    have bound : i.val<ws.length+1 := by simpa using i.isLt
    by_cases lt : i.val<ws.length
    · rw [List.getElem_append_left lt]
      exact rep.cells ⟨i.val,lt⟩
    · rw [List.getElem_append_right (by omega)]
      have index : i.val-ws.length=0 := by omega
      simp only [index,List.getElem_cons_zero]
      exact materialise_outside_zero large ws (by omega) _ (by dsimp only; omega)

theorem verify_truncated_zero {I : Instance} {b : Nat} (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) (room : ws.length+3<2^(globalWidth I b+1))
    (passes : verify I b fit (wordStream (ws++[zeroWord _]))=true) :
    let large := widened_large (global_large I b)
    let h := (materialise large ws (by omega)).heap
    let handle := extendedDescriptor large ws room
    h.allocatedWords=ws.length+2 ∧ h.allocatedWords<handle.length.val+2 ∧
    verifyBuffer I b fit h handle=true := by
  dsimp only
  have fact := truncated_zero_filled (widened_large (global_large I b)) ws room
  refine ⟨fact.1,fact.2.1,?_⟩
  unfold verifyBuffer
  rw [fact.2.2]
  exact passes

theorem genuinely_truncated_certificate_accepted :
    ∃ (ws : List (Word flatWidth)) (room : ws.length+3<2^flatWidth),
      let large := widened_large (global_large flatInstance 4)
      let h := (materialise large ws (show ws.length+2<2^flatWidth by omega)).heap
      let handle := extendedDescriptor large ws room
      h.allocatedWords=ws.length+2 ∧ h.allocatedWords<handle.length.val+2 ∧
      verifyBuffer flatInstance 4 flat_fits h handle=true := by
  obtain ⟨ws,last⟩ := zero_suffix_words
  have cap := zero_suffix_room
  rw [last,List.length_append,List.length_singleton] at cap
  have pass := zero_suffix_accept
  unfold serialize at pass
  rw [last] at pass
  have room : ws.length+3<2^flatWidth := by omega
  exact ⟨ws,room,verify_truncated_zero flat_fits ws room pass⟩

end Ohlc.WitnessVerifier

