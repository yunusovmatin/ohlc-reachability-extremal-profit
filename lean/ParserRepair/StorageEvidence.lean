import ParserRepair.ViewEntry
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

/-- The fixed-record wire layout of a validated view. The view contains
    no payload copies. The backing allocation is a separate parameter. -/
def viewFields {w : Nat} (v : View w) : List (Word w) :=
  outputFields v.output++v.headers.flatMap headerFields

theorem view_fields_length {w : Nat} (v : View w) :
    (viewFields v).length=16+15*v.headers.length := by
  unfold viewFields
  rw [List.length_append,output_fields_length,Witness.flat_length _ _ 15
    (fun h _ => header_fields_length h),Nat.mul_comm v.headers.length 15]

theorem frame_length {w : Nat} {large : 12<2^w} {words : List (Word w)}
    {base : Nat} {ids : List (Fin 10)} {qs : List (QueryImage w)} (frame : Frame large words base ids qs) :
    qs.length=ids.length := by
  induction frame with
  | done => rfl
  | step _ _ _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

theorem checked_view_representation (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (v : View (globalWidth I b+1)) (success : (checkedView I b x).value=some v) :
    BoundaryOK x ∧ v.headers.length=10 ∧ (viewFields v).length=166 ∧
    ∃ img, (guardedParse x).value=some img ∧ v=viewOf img ∧
      Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries ∧
      (loadViews x v.headers 16).value=some img.queries := by
  rw [(checked_view_refines I b x).1] at success
  cases old : (guardedParse x).value with
  | none => rw [old] at success; cases success
  | some img =>
    rw [old] at success
    have e : v=viewOf img := (Option.some.inj success).symm
    subst v
    have facts := guarded_parse_good x img old
    have len := frame_length facts.2.2
    rw [List.length_finRange] at len
    have length : (viewOf img).headers.length=10 := by simp only [viewOf,List.length_map,len]
    refine ⟨facts.1,length,?_,img,rfl,rfl,facts.2.2,load_views_exact facts.2.2⟩
    rw [view_fields_length,length]

/-- One run of the concrete scanner reads only physically backed records.
    Every fixed buffer and cursor fits before a header or node is decoded. -/
theorem scanner_read_safety {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (base k : Nat) (h : base+22*k≤x.words.size) (s : Fin k) :
    let address := base+22*s.val
    let fixed := (readBlock x.words 22 address (by have l:=s.isLt;omega)).value
    address<2^w ∧ fixed.length=22 ∧ ∀ j : Fin 22,
      ∃ offset : Fin x.words.size, offset.val=address+j.val ∧ offset.val<2^w ∧
        fixed[j.val]?=some (arrayWord x.words offset).value := by
  dsimp only
  have ls := s.isLt
  have safe := scan_cursor x trusted base k h s.val (by omega)
  have block := fixed_field_buffer x trusted 22 (base+22*s.val) (by omega) (by decide)
  exact ⟨safe.2.1,block.1,block.2.2⟩

/-- The selected reader allocates an actual finite segment for every
    protocol block, copies the physical words and reads that segment. -/
theorem fixed_protocol_block {w : Nat} (x : External w) (k base : Nat)
    (physical : base+k≤x.words.size) (small : k≤22) :
    let block := allocateBlock x.words k base physical small
    (readBlock x.words k base physical).value=(fixedRead x.words k base physical small).value ∧
    (readBlock x.words k base physical).bitOperations=
      (fixedRead x.words k base physical small).bitOperations+4*fee (parserWidth w) ∧
    block.heap.allocatedWords=k+2 ∧ block.value.val<block.heap.next ∧
    (∀ i : Fin k, i.val+2<block.heap.allocatedWords ∧
      (block.heap.memory block.value ⟨i.val+2,by have h:=i.isLt; have b:=fixed_space w k small;omega⟩).val=
        (x.words[base+i.val]'(by have h:=i.isLt;omega)).val) := by
  have rep := fixed_allocation x.words k base physical small
  simp only [readBlock,dif_pos small]
  exact ⟨trivial,trivial,rep.1,rep.2.1,fun i=>⟨rep.2.2 i,allocated_field x.words k base physical small i⟩⟩

/-- Exact prefix charge used by the selected verifier, including its own
    fixed entry and return allowance. The later adapter is separate. -/
theorem selected_prefix_counter (I : Instance) (b : Nat)
    (x : External (globalWidth I b+1)) :
    let cfg := configuration I b
    let w := cfg.value+1
    let same := congrArg (·+1) (configuration_value I b)
    let v := viewWithWidth I b x w same
    cfg.bitOperations+v.bitOperations+384*fee (parserWidth w)≤51000000000*(scale I b x)^3 := by
  dsimp only
  have p := checked_view_polynomial I b x
  unfold checkedView at p
  dsimp only at p
  have f := scale_fee I b x
  have grow := raise_pow (scale_positive I b x) (show 2≤3 by decide)
  rw [view_with_width_exact,configuration_value] at p ⊢
  omega

theorem checked_view_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) :
    (checkedView I b x).value=(guardedParse x).value.map viewOf ∧
    (checkedView I b x).bitOperations≤50000000000*(N I+1+(globalWidth I b+1)+x.words.size+1)^3 ∧
    (¬BoundaryOK x → (runFromView I b fit x).value=false ∧
       2*I.rest.length≤(runFromView I b fit x).bitOperations) ∧
    (∀ v, (checkedView I b x).value=some v →
      BoundaryOK x ∧ v.headers.length=10 ∧ (viewFields v).length=166 ∧
      ∃ img, (guardedParse x).value=some img ∧ v=viewOf img ∧
        Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries ∧
        (loadViews x v.headers 16).value=some img.queries) ∧
    (runFromView I b fit x).value=guarded fit x ∧
    (let cfg := configuration I b
     let width := cfg.value+1
     let v := viewWithWidth I b x width (congrArg (·+1) (configuration_value I b))
     cfg.bitOperations+v.bitOperations+384*fee (parserWidth width)≤51000000000*(scale I b x)^3) := by
  refine ⟨(checked_view_refines I b x).1,checked_view_polynomial I b x,?_,
    checked_view_representation I b x,view_verifier_exact I b fit x,selected_prefix_counter I b x⟩
  intro bad
  obtain ⟨v,c⟩ := view_verifier_rejects_bad_extent I b fit x bad
  exact ⟨v,Nat.le_trans (width_traversal_charged I b) c⟩

end Ohlc.ParserRepair






