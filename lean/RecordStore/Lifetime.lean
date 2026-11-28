import RecordStore.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

theorem scan_pays_slot_allocations {w : Nat} (x : Array (Word w)) (cap n d k base : Nat)
    (backed : base+22*k≤x.size) :
    24*(scanRecords x cap n d k base backed).visited*fee (parserWidth w)≤
      (scanRecords x cap n d k base backed).bitOperations := by
  induction k generalizing base with
  | zero => simp [scanRecords]
  | succ k ih =>
    rw [scanRecords]
    dsimp only
    split
    · have next := ih (base+22) (by omega)
      dsimp only
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at next ⊢
      omega
    · dsimp only
      omega

theorem header_pays_allocations {w : Nat} (x : Array (Word w)) (cap : Nat) (id : Fin 10) (base : Nat) :
    let r := headerAt x cap id base
    (r.allocated+24*r.slotVisits)*fee (parserWidth w)≤r.bitOperations := by
  unfold headerAt
  simp only [scan_tail_zero]
  split
  · rename_i room
    split
    · split
      · rename_i h
        have pay := scan_pays_slot_allocations x cap
          (field (bankOf x 15 base room (by decide)).value 4).value
          (field (bankOf x 15 base room (by decide)).value 5).value _ (base+15) h
        dsimp only
        rw [Nat.add_mul]
        omega
      · dsimp only; simp only [Nat.add_mul]; omega
    · dsimp only; simp only [Nat.add_mul]; omega
  · dsimp only; simp only [Nat.add_mul]; omega

theorem walk_pays_allocations {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (ids : List (Fin 10)) (start base : Nat) (bound : start+ids.length≤10) (dst : Bank (parserWidth w) 166) :
    let r := walk x large cap ce ids start base bound dst
    (r.headerWords+24*r.slotVisits)*fee (parserWidth w)≤r.bitOperations := by
  induction ids generalizing start base dst with
  | nil => simp [walk]
  | cons id ids ih =>
    simp only [List.length_cons] at bound
    dsimp only
    rw [walk]
    dsimp only
    have pay := header_pays_allocations x cap id base
    dsimp only at pay
    split
    · dsimp only; omega
    · rename_i ready _
      let put := copyInto ready.bank dst (16+15*start) (by omega) 15 (by decide)
      let tail := walk x large cap ce ids (start+1) ready.next (by omega) put.value
      have t := ih (start+1) ready.next (by omega) put.value
      change (tail.headerWords+24*tail.slotVisits)*fee (parserWidth w)≤tail.bitOperations at t
      change (_+tail.headerWords+24*((headerAt x cap id base).slotVisits+tail.slotVisits))*fee (parserWidth w)≤
        _+put.bitOperations+tail.bitOperations+64*fee (parserWidth w)
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at t pay ⊢
      omega

theorem initial_directory_pays (w : Nat) :
    168*fee (parserWidth w)≤(initialDirectory w).bitOperations := by
  let q := parserWidth w
  let F := fee q
  let space := directorySpace w
  let f : Fin 166 → BitWork (Word q) := fun _=>⟨zeroWord _,F⟩
  have h : ∀ (n : Nat) (small : n≤166) (ptr : Word q) (H : Heap q) (cost : Nat),
      cost+n*F≤(fillLoop ptr space f n small H cost).bitOperations := by
    intro n
    induction n with
    | zero => intro _ _ _ _; simp [fillLoop]
    | succ n ih =>
      intro small ptr H cost
      rw [fillLoop]
      have aux := ih (by omega) ptr (writeWord H ptr ⟨n+2,by have p : 168<2^q := space; omega⟩ (zeroWord q)).heap
        (cost+F+fee q+fee q)
      change cost+(n+1)*F≤(fillLoop ptr space f n (by omega)
        (writeWord H ptr ⟨n+2,by have p : 168<2^q := space;omega⟩ (zeroWord q)).heap
        (cost+F+fee q+fee q)).bitOperations
      dsimp only [F] at aux ⊢
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,writeWord] at aux ⊢
      omega
  unfold initialDirectory allocate
  dsimp only
  have p := h 166 (by decide) ⟨1,by have e:=space;change 168<2^q at e;omega⟩
    (writeWord (writeWord (⟨2,168,(emptyHeap q).memory⟩ : Heap q) ⟨1,by have e:=space;change 168<2^q at e;omega⟩
      (zeroWord q) (zeroWord q)).heap ⟨1,by have e:=space;change 168<2^q at e;omega⟩
      ⟨1,by have e:=space;change 168<2^q at e;omega⟩ ⟨166,by have e:=space;change 168<2^q at e;omega⟩).heap 0
  dsimp only [q,F,f,space] at p
  change _≤_ at p
  simp only [writeWord,Nat.zero_add] at p ⊢
  change 168*fee q≤_
  dsimp only [q,emptyHeap,Nat.zero_add] at p ⊢
  change _≤_ at p
  simp only [Nat.reduceAdd] at p ⊢
  have p2 : 166*fee (parserWidth w)≤(fillLoop ⟨1,by have e:=directorySpace w;omega⟩ (directorySpace w)
    (fun _=>⟨zeroWord _,fee (parserWidth w)⟩) 166 (by decide)
    (putWord (putWord (⟨2,168,fun _ _=>zeroWord _⟩ : Heap (parserWidth w)) ⟨1,by have e:=directorySpace w;omega⟩
      (zeroWord _) (zeroWord _)) ⟨1,by have e:=directorySpace w;omega⟩
      ⟨1,by have e:=directorySpace w;omega⟩ ⟨166,by have e:=directorySpace w;omega⟩) 0).bitOperations := p
  clear p
  omega

theorem output_pays_allocations {w : Nat} (x : Array (Word w)) (cap : Nat) :
    (outputAt x cap).allocated*fee (parserWidth w)≤(outputAt x cap).bitOperations := by
  unfold outputAt
  dsimp only
  split <;> dsimp only <;> omega

theorem packed_pays_allocations {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w) :
    let r := packedRecords x large cap ce
    r.historyWords*fee (parserWidth w)≤r.bitOperations := by
  dsimp only [packedRecords]
  have out := output_pays_allocations x cap
  split
  · dsimp only; omega
  · rename_i o _
    let init := initialDirectory w
    let put := copyInto o init.value 0 (by decide) 16 (by decide)
    let r := walk x large cap ce (List.finRange 10) 0 16 (by simp) put.value
    have h := walk_pays_allocations x large cap ce (List.finRange 10) 0 16 (by simp) put.value
    have initPay := initial_directory_pays w
    have alloc := initial_directory_words w
    change (r.headerWords+24*r.slotVisits)*fee (parserWidth w)≤r.bitOperations at h
    change 168*fee (parserWidth w)≤init.bitOperations at initPay
    change init.value.heap.allocatedWords=168 at alloc
    change (_+init.value.heap.allocatedWords+r.headerWords+24*r.slotVisits)*fee (parserWidth w)≤
      _+init.bitOperations+put.bitOperations+r.bitOperations+64*fee (parserWidth w)
    rw [alloc]
    simp only [Nat.add_mul] at h ⊢
    omega

theorem prefix_pays_allocations (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    r.historyWords*fee (parserWidth (globalWidth I b+1))≤r.bitOperations := by
  dsimp only
  rw [prefix_records_eq]
  dsimp only [parseAt]
  split
  · dsimp only
    have h := packed_pays_allocations x.words (widened_large (global_large I b))
      (doubleWork (parserWidth (globalWidth I b+1)) (globalWidth I b+1) 1 0).value (by rw [double_value,Nat.one_mul])
    dsimp only at h
    omega
  · dsimp only
    omega

end Ohlc.RecordStore







