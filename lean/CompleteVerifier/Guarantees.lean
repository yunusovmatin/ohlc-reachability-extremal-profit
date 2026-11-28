import CompleteVerifier.Entry
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical WitnessFinish
attribute [local irreducible] Bridge.vertices runGuarded guardedParse metadata scoreWork storedNodeCheck copyQuery

theorem query_addresses {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (large : 12<2^w) (base : Nat) (id : Fin 10) (a : QueryImage w)
    (here : ParsedHere large id x base a) :
    advance base a.hdr≤x.words.size ∧ advance base a.hdr<2^w ∧
    (∀ i<22*headerCount a.hdr, base+15+i<x.words.size ∧ base+15+i<2^w) ∧
    (∀ (r : Ref a.hdr.dimension.val), InStages a.hdr.stages.val r →
      cellIndex a.hdr.stages.val r<2^parserWidth w) := by
  have backed := physically_backed here
  have capacity := trusted.2.2
  rw [trusted.2.1] at capacity
  refine ⟨backed,by unfold advance; omega, ?_, ?_⟩
  · intro i hi
    have h := physical_access_width x trusted base _ i backed hi
    exact ⟨h.1,h.2.1⟩
  · exact fun r h => cell_index_width a.hdr.stages a.hdr.dimension.isLt r h

theorem query_pool_allocation (I : Instance) (b : Nat) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1))
    (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (shape : QueryShape I (widened_large (global_large I b)) id a) :
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    let p := headerCount a.hdr
    let pool := copyQuery x base a.hdr backed space (widened_large (global_large I b))
    pool.heap.allocatedWords=22*p+2 ∧ pool.heap.allocatedWords<2^(globalWidth I b+1) ∧
    (∀ (i : Fin p) (j : Fin 22),
      pool.value.val<pool.heap.next ∧ 2≤(fieldOffset space i j).val ∧
      (fieldOffset space i j).val<2+(pool.heap.memory pool.value ⟨1,by have h:=widened_large (global_large I b);omega⟩).val) := by
  dsimp only
  obtain ⟨rest,parsed⟩ := here
  obtain ⟨rep,_,size,_⟩ := copy_query_rep I _ id x base a rest parsed shape (physically_backed ⟨rest,parsed⟩)
    (pool_space x trusted base _ (physically_backed (show ParsedHere (widened_large (global_large I b)) id x base a from ⟨rest,parsed⟩)))
  exact ⟨size,by rw [size]; exact pool_space x trusted base _ (physically_backed (show ParsedHere (widened_large (global_large I b)) id x base a from ⟨rest,parsed⟩)),
    fun i j => stored_field_allocated _ _ _ _ rep i j⟩

theorem score_field_width (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    wordWidth (scoreWork I b fit id).value≤globalWidth I b+3 := by
  rw [score_work_value]
  exact PowerStore.actual_scalar_width I b fit (TenStore.componentAt id) (TenStore.signAt id)

theorem accepted_query_scores (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (ids : List (Fin 10)) (as : List (QueryImage (globalWidth I b+1)))
    (frame : Frame (widened_large (global_large I b)) x.words.toList base ids as)
    (scores : List Weight) (pass : (queriesWork I b fit x trusted base ids as frame).value=some scores) :
    scores=ids.map (scoreAt I b fit) ∧ scores.length=ids.length ∧
      ∀ z ∈ scores, wordWidth z≤globalWidth I b+3 := by
  rw [queries_work_value] at pass
  have same := (gather_scores_exact I b fit ids as scores pass).1
  refine ⟨same,by rw [same,List.length_map],?_⟩
  intro z hz
  rw [same] at hz
  obtain ⟨id,_,rfl⟩ := List.mem_map.mp hz
  exact PowerStore.actual_scalar_width I b fit (TenStore.componentAt id) (TenStore.signAt id)

theorem malformed_preflight (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : ¬ BoundaryOK x) :
    (runGuarded I b fit x).value=false ∧
    (runGuarded I b fit x).bitOperations=preflightFee x+264*fee (parserWidth (globalWidth I b+1)) := by
  obtain ⟨value,cost⟩ := guarded_parse_rejected_charge x bad
  have same : runGuarded I b fit x=⟨false,(guardedParse x).bitOperations+256*fee (parserWidth (globalWidth I b+1))⟩ := by
    unfold runGuarded
    dsimp only
    split
    · rfl
    · rename_i img impossible
      rw [value] at impossible
      cases impossible
  rw [same,cost]
  exact ⟨rfl,by dsimp only; omega⟩

theorem emitted_accepts (I : Instance) (b : Nat) (fit : InputFits I b) :
    (runGuarded I b fit (emittedInput I b fit)).value=true :=
  (guarded_value I b fit _).trans (guarded_emitted_acceptance I b fit)

theorem accepted_report (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : (runGuarded I b fit x).value=true) :
    ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
      TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value ∧
      ∀ g : Goal, (resultId g img.output).val=(resultId g (actualImage I b fit).output).val :=
  guarded_preserves_report I b fit x ((guarded_value I b fit x).symm.trans pass)

theorem accepted_queries (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : (runGuarded I b fit x).value=true) :
    ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
      img.queries.length=10 ∧
      (∀ k : Fin 10, ∀ hk : k.val<img.queries.length,
        independentlyCheck I b fit k img.queries[k.val]=true) ∧
      checkOutput (widened_large (global_large I b))
        (fun id => componentRaw I (TenStore.componentAt id) (TenStore.signAt id)) img.output=true := by
  rw [parse_packed_exact]
  exact verify_checked I b fit _ (guarded_accept_implies_bitstream fit x ((guarded_value I b fit x).symm.trans pass))

theorem rejected_forged_empty {I : Instance} {b : Nat} (fit : InputFits I b) :
    (runGuarded I b fit ⟨#[],WitnessVerifier.forgedEmpty (globalWidth I b+1)
      (widened_large (global_large I b))⟩).value=false :=
  (guarded_value I b fit _).trans (guarded_forged_empty fit)

theorem rejected_truncation {I : Instance} {b : Nat} (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) (room : ws.length+3<2^(globalWidth I b+1)) :
    (runGuarded I b fit ⟨ws.toArray,WitnessVerifier.extendedDescriptor
      (widened_large (global_large I b)) ws room⟩).value=false :=
  (guarded_value I b fit _).trans (guarded_truncation fit ws room)

theorem guarded_counter_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (runGuarded I b fit x).value=guarded fit x ∧
    (runGuarded I b fit x).bitOperations≤10^20*(N I+1+(globalWidth I b+1)+x.words.size+1)^9 ∧
    (¬ BoundaryOK x → (runGuarded I b fit x).value=false ∧
      (runGuarded I b fit x).bitOperations=preflightFee x+264*fee (parserWidth (globalWidth I b+1))) ∧
    (∀ img, (guardedParse x).value=some img →
      BoundaryOK x ∧ Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries) ∧
    (∀ id, wordWidth (scoreWork I b fit id).value≤globalWidth I b+3) ∧
    ((runGuarded I b fit x).value=true →
      ∃ img, parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
        TenStore.packetValue img.output.results=(TenStore.evaluate I b fit).value) ∧
    (runGuarded I b fit (emittedInput I b fit)).value=true := by
  refine ⟨guarded_value I b fit x,verifier_cost I b fit x,malformed_preflight I b fit x,?_,
    score_field_width I b fit,?_,emitted_accepts I b fit⟩
  · intro img ok
    have p := guarded_parse_good x img ok
    exact ⟨p.1,p.2.2⟩
  · intro pass
    obtain ⟨img,parse,same,_⟩ := accepted_report I b fit x pass
    exact ⟨img,parse,same⟩

end Ohlc.CompleteVerifier



