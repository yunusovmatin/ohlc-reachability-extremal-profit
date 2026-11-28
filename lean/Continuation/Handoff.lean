import Continuation.Agreement
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

structure Loaded (w : Nat) where
  retained : Option (Heap (parserWidth w))
  count : Nat
  historyWords : Nat
  bitOperations : Nat

/-- A successful result refers back to the directory and the physical array
    supplied by its caller. Neither immutable owner is copied. -/
def loadBacked {w : Nat} (x : External w) (d : Bank (parserWidth w) 166) : Loaded w :=
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let ce : cap.value=2^w := by rw [double_value,Nat.one_mul]
  let fixed := cap.bitOperations+64*fee q
  if safe : boundaryCap x cap.value then
    let directory := handoffWithCap (w:=w) d
    let front := fixed+directory.bitOperations
    match directory.value with
    | none => ⟨none,0,0,front⟩
    | some v =>
      if atBase : 16≤x.words.size then
        if bounded : v.headers.length≤10 then
          let s := collect x cap.value ce safe v.headers 16 atBase (emptyHeap q)
            (by change 1+v.headers.length≤11;omega)
          ⟨if s.accepted then some s.heap else none,s.doneCount,s.heap.allocatedWords,
            front+s.bitOperations+32*fee q⟩
        else ⟨none,0,0,front+32*fee q⟩
      else ⟨none,0,0,front+32*fee q⟩
  else ⟨none,0,0,fixed⟩

theorem load_backed_bad {w : Nat} (x : External w) (d : Bank (parserWidth w) 166)
    (bad : ¬BoundaryOK x) :
    (loadBacked x d).retained=none ∧ (loadBacked x d).historyWords=0 := by
  unfold loadBacked
  dsimp only
  rw [dif_neg (fun h=>bad ((boundary_cap_exact x _ (by rw [double_value,Nat.one_mul])).mp h))]
  exact ⟨rfl,rfl⟩

theorem load_backed_cost {w : Nat} (x : External w) (d : Bank (parserWidth w) 166) :
    let r := loadBacked x d
    r.count≤10 ∧ r.historyWords=4*r.count ∧
    r.bitOperations≤(16*w+4700)*fee (parserWidth w) := by
  have db := handoff_with_cap_cost (w:=w) d
  unfold loadBacked
  dsimp only
  split
  · rename_i safe
    cases eq : (handoffWithCap (w:=w) d).value with
    | none =>
      dsimp only
      rw [double_cost]
      simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc] at db ⊢
      exact ⟨by decide,trivial,by omega⟩
    | some v =>
      dsimp only
      split
      · rename_i base
        split
        · rename_i len
          have hc := collect_counts x (doubleWork (parserWidth w) w 1 0).value
            (by rw [double_value,Nat.one_mul]) safe v.headers 16 base (emptyHeap _) (by
              change 1+v.headers.length≤11
              omega)
          dsimp only at hc ⊢
          rw [double_cost]
          have cc := hc.1
          have words := hc.2.2.2.1
          have cb := hc.2.2.2.2
          change _ = 0+_ at words
          have hl : 81*v.headers.length+24≤834 := by omega
          have mul := Nat.mul_le_mul_right (fee (parserWidth w)) hl
          simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc] at db cb ⊢
          exact ⟨by omega,by simpa only [Nat.zero_add] using words,by omega⟩
        · dsimp only
          rw [double_cost]
          simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc] at db ⊢
          exact ⟨by decide,trivial,by omega⟩
      · dsimp only
        rw [double_cost]
        simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc] at db ⊢
        exact ⟨by decide,trivial,by omega⟩
  · dsimp only
    rw [double_cost]
    simp only [Nat.zero_add,Nat.add_mul,Nat.mul_assoc]
    exact ⟨by decide,trivial,by omega⟩

theorem load_backed_exact {w : Nat} (x : External w) (d : Bank (parserWidth w) 166)
    (v : View w) (dir : DirectoryRep d v) (safe : BoundaryOK x) (large : 12<2^w)
    (as : List (QueryImage w)) (headers : v.headers=as.map (·.hdr))
    (frame : Frame large x.words.toList 16 (List.finRange 10) as) :
    let r := loadBacked x d
    (loadViews x v.headers 16).value=some as ∧ r.count=10 ∧ r.historyWords=40 ∧
      ∃ H,r.retained=some H ∧ H.next=11 ∧ Backed x H 1 16 as := by
  have len := frame_length frame
  rw [List.length_finRange] at len
  have hlen : v.headers.length=10 := by rw [headers,List.length_map,len]
  have started : 16≤x.words.size := by
    have ending : ∀ {base ids qs}, Frame large x.words.toList base ids qs → qs≠[] → base≤x.words.size := by
      intro base ids qs framed hn
      cases framed with
      | done => exact False.elim (hn rfl)
      | step =>
        rename_i id restIds a tail rest parsed tailFrame
        have p := physically_backed (show ParsedHere large id x base a from ⟨rest,parsed⟩)
        omega
    exact ending frame (by intro z; rw [z] at len; cases len)
  let cap := doubleWork (parserWidth w) w 1 0
  have ce : cap.value=2^w := by rw [double_value,Nat.one_mul]
  have trust := (boundary_cap_exact x _ ce).mpr safe
  have bounded : v.headers.length≤10 := by omega
  have room : (emptyHeap (parserWidth w)).next+(as.map (·.hdr)).length≤11 := by
    change 1+_≤11
    rw [List.length_map,len]
    decide
  let r := collect x cap.value ce trust (as.map (·.hdr)) 16 started (emptyHeap _) room
  have back : r.accepted=true ∧ Backed x r.heap 1 16 as :=
    collect_frame x cap.value ce trust frame started (emptyHeap _) room
  have c := collect_counts x cap.value ce trust (as.map (·.hdr)) 16 started (emptyHeap _) room
  have all := c.2.1 back.1
  change r.doneCount=(as.map (·.hdr)).length at all
  rw [List.length_map,len] at all
  have next : r.heap.next=1+r.doneCount := c.2.2.1
  have words : r.heap.allocatedWords=0+4*r.doneCount := c.2.2.2.1
  have outcome : (loadBacked x d).retained=some r.heap ∧
      (loadBacked x d).count=r.doneCount ∧ (loadBacked x d).historyWords=r.heap.allocatedWords := by
    unfold loadBacked
    dsimp only
    rw [dif_pos trust, handoff_with_cap_exact d v dir hlen]
    dsimp only
    rw [dif_pos started,dif_pos bounded]
    simp only [headers]
    change (if r.accepted then some r.heap else none)=some r.heap ∧
      r.doneCount=r.doneCount ∧ r.heap.allocatedWords=r.heap.allocatedWords
    rw [back.1]
    exact ⟨rfl,rfl,rfl⟩
  exact ⟨headers ▸ load_views_exact frame,outcome.2.1.trans all,by omega,
    r.heap,outcome.1,by omega,back.2⟩
theorem retained_counts {w : Nat} (x : External w) (d : Bank (parserWidth w) 166)
    (H : Heap (parserWidth w)) (live : (loadBacked x d).retained=some H) :
    H.allocatedWords=(loadBacked x d).historyWords ∧ H.next=1+(loadBacked x d).count := by
  unfold loadBacked at live ⊢
  dsimp only at live ⊢
  split
  · rename_i safe
    simp only [dif_pos safe] at live
    split
    · rename_i e
      simp only [e] at live
      cases live
    · rename_i v e
      simp only [e] at live
      split
      · rename_i start
        rw [dif_pos start] at live
        split
        · rename_i len
          rw [dif_pos len] at live
          dsimp only at live ⊢
          let c := doubleWork (parserWidth w) w 1 0
          let s := collect x c.value (by rw [double_value,Nat.one_mul]) safe v.headers 16 start (emptyHeap _) (by
            change 1+v.headers.length≤11
            omega)
          change (if s.accepted then some s.heap else none)=some H at live
          split at live
          · cases live; exact ⟨rfl,(collect_counts x c.value (by rw [double_value,Nat.one_mul]) safe v.headers 16 start (emptyHeap _) _).2.2.1⟩
          · cases live
        · rename_i n; rw [dif_neg n] at live; cases live
      · rename_i n; rw [dif_neg n] at live; cases live
  · rename_i n; rw [dif_neg n] at live; cases live

end Ohlc.Continuation
