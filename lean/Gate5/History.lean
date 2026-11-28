import Gate5.Cost
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.Gate5
open Storage Bit Arena Tropical Weighted RecordStore PostShape CompleteVerifier WitnessCertificate Witness GuardedVerifier ParserRepair StoredNodes Continuation SingleQuery
attribute [local irreducible] PostShape.readStored queryArenaHistory checkedView prefixManifest guardedParse

theorem query_arena_at_handoff (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v)
    (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (H : Heap (parserWidth (globalWidth I b+1))) (img : CertificateImage (globalWidth I b+1))
    (len : img.queries.length=10)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) (i : Fin 10) :
    let live := readStored I b fit i x H d
    let a := img.queries[i.val]'(by rw [len];exact i.isLt)
    ∃ (base : Nat) (trust : BoundaryOK x)
      (here : ParsedHere (widened_large (global_large I b)) i x base a),
      (Continuation.readQuery H d (2^(globalWidth I b+1)) rfl i).value=
        some ⟨a.hdr,base,advance base a.hdr⟩ ∧
      live.value.val<live.heap.next ∧ live.heap.next<2^(globalWidth I b+3) ∧
      live.heap.allocatedWords=5 ∧
      queryArenaHistory I b fit i x base a.hdr (physically_backed here)
        (pool_space x trust base _ (physically_backed here))≤1000000*(scale I b x)^7 := by
  obtain ⟨d',H',img',q,trust,len',man',parsed',found,header,ending,_,here⟩ :=
    stored_input_exact I b x v ok i
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (man.symm.trans man'))
  have ei := Option.some.inj (parsed.symm.trans parsed')
  subst img'
  let a := img.queries[i.val]'(by rw [len];exact i.isLt)
  have record : q=⟨a.hdr,q.base,advance q.base a.hdr⟩ := by
    cases q with
    | mk h start stop =>
      change h=a.hdr at header
      change stop=advance start a.hdr at ending
      rw [header,ending]
  have location := found.trans (congrArg some record)
  obtain ⟨_,_,valid,space,words,_,cost,_⟩ :=
    installed_single_query_root I b fit i x H d trust q.base a here location
  exact ⟨q.base,trust,here,location,valid,space,words,cost⟩

/-- Mathematical event projection. Executing the verifier does not enumerate
    this list or recompute arena histories. -/
def Visited (n : Nat) (room : n≤10) : List (Fin 10) :=
  (List.finRange n).map (fun i=>⟨i.val,by have h:=i.isLt;omega⟩)

theorem visited_length (n : Nat) (room : n≤10) : (Visited n room).length=n := by
  simp only [Visited,List.length_map,List.length_finRange]

theorem visited_order (n : Nat) (room : n≤10) (j : Fin n) :
    (Visited n room)[j.val]'(by rw [visited_length];exact j.isLt)=
      ⟨j.val,by have h:=j.isLt;omega⟩ := by
  apply Fin.ext
  simp only [Visited,List.getElem_map,List.getElem_finRange]
  rfl

theorem sum_charge {α : Type} (xs : List α) (charges : α → Nat) (B : Nat)
    (bounded : ∀ i,charges i≤B) :
    (xs.map charges).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have h := bounded i
    omega

theorem stored_query_ownership (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (v : View (globalWidth I b+1))
    (ok : (checkedView I b x).value=some v) (img : CertificateImage (globalWidth I b+1))
    (len : img.queries.length=10)
    (w : Nat) (same : w=globalWidth I b+1)
    (H : Heap (parserWidth (globalWidth I b+1))) (d : Bank (parserWidth (globalWidth I b+1)) 166)
    (man : (prefixManifest I b x).value=some (d,H))
    (parsed : (guardedParse x).value=some img) :
    let r := (dispatchQueries I b fit w same x H d).value
    ∃ room : r.visits≤10, ∃ hist : Fin 10 → Nat,
      (∀ i, let result := readStored I b fit i x H d
        let a := img.queries[i.val]'(by rw [len];exact i.isLt)
        ∃ (base : Nat) (trust : BoundaryOK x)
          (here : ParsedHere (widened_large (global_large I b)) i x base a),
          hist i=queryArenaHistory I b fit i x base a.hdr (physically_backed here)
            (pool_space x trust base _ (physically_backed here)) ∧
          result.value.val<result.heap.next ∧ result.heap.next<2^(globalWidth I b+3) ∧
          result.heap.allocatedWords=5) ∧
      (∀ i : Fin 20, r.scores.ptr.val<r.scores.heap.next ∧
        2≤i.val+2 ∧ i.val+2<r.scores.heap.allocatedWords ∧ i.val+2<2^(w+2)) ∧
      (prefixRecords I b x).historyWords+H.allocatedWords+r.scores.heap.allocatedWords+
        ((Visited r.visits room).map hist).sum≤
        356+240*x.words.size+62+r.visits*(1000000*(scale I b x)^7) := by
  classical
  let r := (dispatchQueries I b fit w same x H d).value
  let B := 1000000*(scale I b x)^7
  obtain ⟨_,room,_,words,_,_,_,_⟩ := stored_dispatch I b fit x v ok img len w same H d man parsed
  obtain ⟨d',H',_,man',_,_,_,_,_,_,hwords,_⟩ := parsed_handoff I b x v ok
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (man.symm.trans man'))
  have bounded (i : Fin 10) :
      ∃ h : Nat, h≤B ∧
        let result := readStored I b fit i x H d
        let a := img.queries[i.val]'(by rw [len]; exact i.isLt)
        ∃ (base : Nat) (trust : BoundaryOK x)
          (here : ParsedHere (widened_large (global_large I b)) i x base a),
          h=queryArenaHistory I b fit i x base a.hdr (physically_backed here)
            (pool_space x trust base _ (physically_backed here)) ∧
          result.value.val<result.heap.next ∧ result.heap.next<2^(globalWidth I b+3) ∧
          result.heap.allocatedWords=5 := by
    obtain ⟨base,trust,here,_,live,space,used,upper⟩ :=
      query_arena_at_handoff I b fit x v ok d H img len man parsed i
    exact ⟨_,upper,base,trust,here,rfl,live,space,used⟩
  let hist (i : Fin 10) := (bounded i).choose
  have selects (i : Fin 10) := (bounded i).choose_spec
  refine ⟨room,hist,fun i=>(selects i).2,?_,?_⟩
  · intro i
    obtain ⟨live,first,last,wide⟩ := raw_address r.scores i
    rw [r.scores.extent] at last
    have h : i.val+2<22 := last
    change r.scores.heap.allocatedWords=22 at words
    exact ⟨live,first,by rw [words];exact h,wide⟩
  · have pre := (complete_record_prefix I b x).2.2.1
    have hs := sum_charge (Visited r.visits room) hist B (fun i=>(selects i).1)
    rw [visited_length] at hs
    change _≤356+240*x.words.size+62+r.visits*B
    change r.scores.heap.allocatedWords=22 at words
    change ((Visited r.visits room).map hist).sum≤r.visits*B at hs
    change _+H.allocatedWords+r.scores.heap.allocatedWords+((Visited r.visits room).map hist).sum≤_
    omega

end Ohlc.Gate5
