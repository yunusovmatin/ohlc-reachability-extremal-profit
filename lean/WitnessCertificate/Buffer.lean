import WitnessCertificate.Format
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit

/-- Write the prepared list consecutively. The loop never indexes into
    the input list, and every write advances the word offset by one. -/
def writeForward {w : Nat} (ptr : Word w) :
    (H : Heap w) → (k : Nat) → (ws : List (Word w)) → k+ws.length<2^w → Action w Unit
  | H,_,[],_ => ⟨(),H,4*fee w⟩
  | H,k,x::xs,room =>
    let wr := writeWord H ptr ⟨k,by simp only [List.length_cons] at room; omega⟩ x
    let rest := writeForward ptr wr.heap (k+1) xs (by simp only [List.length_cons] at room; omega)
    ⟨(),rest.heap,wr.bitOperations+rest.bitOperations+8*fee w⟩

theorem write_forward_cost {w : Nat} (ptr : Word w) (H : Heap w) (k : Nat) (ws : List (Word w))
    (room : k+ws.length<2^w) :
    (writeForward ptr H k ws room).bitOperations=(9*ws.length+4)*fee w := by
  induction ws generalizing H k with
  | nil => simp [writeForward]
  | cons x xs ih =>
    dsimp only [writeForward,writeWord,List.length_cons]
    rw [ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem write_forward_heap {w : Nat} (ptr : Word w) (H : Heap w) (k : Nat) (ws : List (Word w))
    (room : k+ws.length<2^w) :
    (writeForward ptr H k ws room).heap.next=H.next ∧
      (writeForward ptr H k ws room).heap.allocatedWords=H.allocatedWords := by
  induction ws generalizing H k with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    dsimp only [writeForward,writeWord]
    exact ih _ _ _

theorem write_forward_before {w : Nat} (ptr : Word w) (H : Heap w) (k : Nat) (ws : List (Word w))
    (room : k+ws.length<2^w) (p : Word w) (before : p.val<k) :
    (writeForward ptr H k ws room).heap.memory ptr p=H.memory ptr p := by
  induction ws generalizing H k with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [writeForward]
    rw [ih _ _ _ (by omega)]
    apply put_other_offset
    intro e
    have h := congrArg Fin.val e
    dsimp only at h
    omega

theorem write_forward_cell {w : Nat} (ptr : Word w) (H : Heap w) (k : Nat) (ws : List (Word w))
    (room : k+ws.length<2^w) (i : Fin ws.length) :
    (writeForward ptr H k ws room).heap.memory ptr ⟨k+i.val,by have h := i.isLt; omega⟩=ws[i.val] := by
  induction ws generalizing H k with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    dsimp only [writeForward]
    have lt : i.val<xs.length+1 := i.isLt
    by_cases z : i.val=0
    · rw [write_forward_before _ _ _ _ _ _ (by dsimp only; omega)]
      have atHead : (⟨k+i.val,by omega⟩ : Word w)=⟨k,by omega⟩ := Fin.ext (by simp [z])
      rw [atHead]
      simpa only [writeWord,z,List.getElem_cons_zero] using
        put_same H ptr (⟨k,by omega⟩ : Word w) x
    · let j : Fin xs.length := ⟨i.val-1,by omega⟩
      have add : k+i.val=k+1+j.val := by dsimp only [j]; omega
      have rest : k+1+xs.length<2^w := by simp only [List.length_cons] at room; omega
      have rd := ih (writeWord H ptr ⟨k,by omega⟩ x).heap (k+1) rest j
      have wide : k+1+j.val<2^w := by
        simp only [List.length_cons] at room
        have h := j.isLt
        omega
      have idx : (⟨k+i.val,by omega⟩ : Word w)=⟨k+1+j.val,wide⟩ := Fin.ext add
      rw [idx,rd]
      have eq : i.val=j.val+1 := by dsimp only [j]; omega
      simp only [eq,List.getElem_cons_succ]

structure Buffer (w : Nat) where
  segment : Word w
  length : Word w

def materialise {w : Nat} (large : 12<2^w) (ws : List (Word w)) (room : ws.length+2<2^w) :
    Action w (Buffer w) :=
  let reserved := allocate (emptyHeap w) (lit large 9 (by decide)) ws.length room
    (by change 2<2^w; omega) (fun _ => ⟨zeroWord w,2*fee w⟩)
  let out := writeForward reserved.value reserved.heap 2 ws (by omega)
  ⟨⟨reserved.value,⟨ws.length,by omega⟩⟩,out.heap,reserved.bitOperations+out.bitOperations+12*fee w⟩

structure BufferRep {w : Nat} (H : Heap w) (b : Buffer w) (ws : List (Word w)) : Prop where
  live : b.segment.val<H.next
  length : b.length.val=ws.length
  extent : ws.length+2<2^w
  cells : ∀ i : Fin ws.length,H.memory b.segment ⟨i.val+2,by have h:=i.isLt; omega⟩=ws[i.val]

theorem materialise_rep {w : Nat} (large : 12<2^w) (ws : List (Word w)) (room : ws.length+2<2^w) :
    let out := materialise large ws room
    BufferRep out.heap out.value ws ∧ out.heap.next=2 ∧ out.heap.allocatedWords=ws.length+2 ∧
    out.bitOperations≤(13*ws.length+21)*fee w := by
  let r := allocate (emptyHeap w) (lit large 9 (by decide)) ws.length room
    (by change 2<2^w; omega) (fun _ => ⟨zeroWord w,2*fee w⟩)
  let a := writeForward r.value r.heap 2 ws (by omega)
  have rNext : r.heap.next=2 := allocate_next _ _ _ _ _ _
  have rWords : r.heap.allocatedWords=ws.length+2 := by
    simpa only [emptyHeap,Nat.zero_add] using allocate_words (emptyHeap w) (lit large 9 (by decide))
      ws.length room (by change 2<2^w; omega : (emptyHeap w).next+1<2^w) (fun _ => ⟨zeroWord w,2*fee w⟩)
  have h := write_forward_heap r.value r.heap 2 ws (by omega)
  have next : a.heap.next=2 := h.1.trans rNext
  have size : a.heap.allocatedWords=ws.length+2 := h.2.trans rWords
  have rid : r.value.val=1 := rfl
  have safe : r.value.val<a.heap.next := by rw [rid,next]; decide
  have wc := write_forward_cost r.value r.heap 2 ws (by omega)
  have rc : r.bitOperations≤ws.length*(2*fee w+2*fee w)+5*fee w :=
    allocate_cost _ _ _ _ _ _ _ (fun _ => Nat.le_refl _)
  dsimp only [materialise]
  refine ⟨⟨safe,rfl,room,?_⟩,next,size,?_⟩
  · intro i
    have same : (⟨i.val+2,by have h:=i.isLt; omega⟩ : Word w)=⟨2+i.val,by have h:=i.isLt; omega⟩ := Fin.ext (by change i.val+2=2+i.val; omega)
    rw [same]
    exact write_forward_cell r.value r.heap 2 ws (by omega) i
  · change r.bitOperations+a.bitOperations+12*fee w≤_
    change a.bitOperations=_ at wc
    rw [wc]
    have d : 13*ws.length=4*ws.length+9*ws.length := by omega
    have f : 2*fee w+2*fee w=4*fee w := by omega
    rw [d]
    simp only [Nat.add_mul] at ⊢
    have h : ws.length*(4*fee w)=4*ws.length*fee w := by ac_rfl
    rw [f,h] at rc
    omega

end Ohlc.WitnessCertificate
