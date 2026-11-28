import WitnessVerifier.BufferBoundary
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.WitnessVerifier
open Storage Bit Arena Witness Weighted Tropical WitnessCertificate

def flatInstance : Instance := ⟨⟨1,1,1,by decide,by decide⟩,⟨0,0,0,0,by decide,by decide⟩,[],by decide⟩

theorem flat_fits : InputFits flatInstance 4 := by
  change intWidth 1≤4 ∧ intWidth 1≤4 ∧ ∀ p∈[0,0,0,0],intWidth p≤4
  simp [intWidth,natWidth,binary_depth_log]
  all_goals simp [Nat.log2_def]

abbrev flatWidth : Nat := globalWidth flatInstance 4+1

def finalBlank : QueryImage flatWidth :=
  let v := (Bridge.vertices flatInstance).length
  let header : QueryHeader flatWidth :=
    ⟨⟨9,by decide⟩,⟨4,by decide⟩,⟨1,by decide⟩,⟨1,by decide⟩,⟨v,by decide⟩,
      zeroWord _,⟨1,by decide⟩,blankRoot _⟩
  ⟨header,List.replicate (2*(v*v)) (blankSlot _)⟩

theorem blank_good : GoodImage (widened_large (global_large flatInstance 4)) 9 finalBlank := by
  unfold GoodImage
  decide

theorem blank_pass : queryCheck flatInstance (widened_large (global_large flatInstance 4)) 9 finalBlank .infinity=true := by decide

theorem flat_last_raw : componentRaw flatInstance .quotaLoss true=.infinity := by
  have maxZero := (Output.no_entry_outputs flatInstance (by trivial) (by decide)).2.2.2.1
  change maxChoose (Output.componentMaximum flatInstance .quotaNonloss)
    (Output.componentMaximum flatInstance .quotaLoss)=.infinity at maxZero
  have last : Output.componentMaximum flatInstance .quotaLoss=.infinity := by
    cases p : Output.componentMaximum flatInstance .quotaNonloss <;>
      cases q : Output.componentMaximum flatInstance .quotaLoss <;>
      simp_all [maxChoose,choose,negate]
  have e := component_reference flatInstance .quotaLoss true
  change negate (componentRaw flatInstance .quotaLoss true)=
    Preparation.componentMaximum flatInstance (Preparation.buildCache flatInstance).value .quotaLoss at e
  rw [Preparation.component_maximum_agrees,Scatter.component_maximum_agrees,last] at e
  cases h : componentRaw flatInstance .quotaLoss true <;> simp_all [negate]

attribute [local irreducible] WitnessFinish.construct actualImage routedQuery verify componentRaw

def imageAt (i : Fin 10) : QueryImage flatWidth :=
  if i=9 then finalBlank else routedQuery flatInstance 4 flat_fits (WitnessFinish.construct flatInstance 4 flat_fits) rfl i

def zeroSuffixImage : CertificateImage flatWidth :=
  ⟨(actualImage flatInstance 4 flat_fits).output,(List.finRange 10).map imageAt⟩

theorem each_image_good (i : Fin 10) :
    GoodImage (widened_large (global_large flatInstance 4)) i (imageAt i) := by
  unfold imageAt
  split
  · rename_i h
    subst i
    exact blank_good
  · exact query_image_valid flatInstance 4 flat_fits i

theorem each_image_pass (i : Fin 10) :
    independentlyCheck flatInstance 4 flat_fits i (imageAt i)=true := by
  unfold imageAt
  split
  · rename_i h
    subst i
    unfold independentlyCheck
    rw [independent_score]
    change queryCheck flatInstance _ 9 finalBlank (componentRaw flatInstance .quotaLoss true)=true
    rw [flat_last_raw]
    exact blank_pass
  · exact actual_query_accepted flatInstance 4 flat_fits i

theorem mapped_query_scores (I : Instance) (b : Nat) (fit : InputFits I b)
    (f : Fin 10 → QueryImage (globalWidth I b+1))
    (passes : ∀ i,independentlyCheck I b fit i (f i)=true) (ids : List (Fin 10)) :
    gatherScores I b fit ids (ids.map f)=some (ids.map (scoreAt I b fit)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
    have pass := passes i
    change queryCheck I _ i (f i) (scoreAt I b fit i)=true at pass
    simp [gatherScores,pass,ih]

theorem mapped_certificate_accept (I : Instance) (b : Nat) (fit : InputFits I b)
    (f : Fin 10 → QueryImage (globalWidth I b+1))
    (good : ∀ i,GoodImage (widened_large (global_large I b)) i (f i))
    (passes : ∀ i,independentlyCheck I b fit i (f i)=true) :
    verify I b fit (serialize ⟨(actualImage I b fit).output,(List.finRange 10).map f⟩)=true := by
  let img : CertificateImage (globalWidth I b+1) := ⟨(actualImage I b fit).output,(List.finRange 10).map f⟩
  have checked := read_output_exact (global_large I b) (TenStore.directorySpace I b) _ _
    (WitnessFinish.construct_rep I b fit)
  have output : OutputOK (widened_large (global_large I b)) img.output := by
    dsimp only [img]
    unfold actualImage
    exact checked.1
  have parseExact : parse (widened_large (global_large I b)) (serialize img)=some img :=
    certificate_roundtrip (widened_large (global_large I b)) img.output f output good
  change verify I b fit (serialize img)=true
  unfold verify
  dsimp only
  rw [parseExact]
  dsimp only
  have scores := mapped_query_scores I b fit f passes (List.finRange 10)
  change gatherScores I b fit (List.finRange 10) img.queries=_ at scores
  rw [scores]
  dsimp only
  have exactRaw := funext (checked_scores_actual I b fit _ _ scores)
  rw [exactRaw]
  exact actual_output_accepted I b fit

theorem zero_suffix_accept :
    verify flatInstance 4 flat_fits (serialize zeroSuffixImage)=true :=
  mapped_certificate_accept flatInstance 4 flat_fits imageAt each_image_good each_image_pass

theorem query_word_count_mono {w : Nat} {f g : Fin 10 → QueryImage w}
    (ids : List (Fin 10)) (bound : ∀ i,(queryWords (f i)).length≤(queryWords (g i)).length) :
    ((ids.map f).flatMap queryWords).length≤((ids.map g).flatMap queryWords).length := by
  induction ids with
  | nil => exact Nat.le_refl _
  | cons i ids ih =>
    simp only [List.map_cons,List.flatMap_cons,List.length_append]
    exact Nat.add_le_add (bound i) ih

theorem last_image_smaller (i : Fin 10) :
    (queryWords (imageAt i)).length≤
      (queryWords (routedQuery flatInstance 4 flat_fits (WitnessFinish.construct flatInstance 4 flat_fits) rfl i)).length := by
  unfold imageAt
  split
  · rename_i h
    subst i
    let a := routedQuery flatInstance 4 flat_fits (WitnessFinish.construct flatInstance 4 flat_fits) rfl 9
    have original := actual_query_accepted flatInstance 4 flat_fits 9
    have shape := (query_check_sound flatInstance _ 9 a _ original).1
    obtain ⟨_,dim,_,len⟩ := shape
    have short : finalBlank.cells.length=2*((Bridge.vertices flatInstance).length*(Bridge.vertices flatInstance).length) := by
      simp only [finalBlank,List.length_replicate]
    rw [query_words_length,query_words_length,short]
    change _≤15+22*a.cells.length
    rw [len,dim]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 22 (Nat.mul_le_mul_right _ (by omega))) 15
  · exact Nat.le_refl _

theorem replacement_length_le (I : Instance) (b : Nat) (fit : InputFits I b)
    (f : Fin 10 → QueryImage (globalWidth I b+1))
    (bound : ∀ i,(queryWords (f i)).length≤
      (queryWords (routedQuery I b fit (WitnessFinish.construct I b fit) rfl i)).length) :
    (certificateWords ⟨(actualImage I b fit).output,(List.finRange 10).map f⟩).length≤
      (certificateWords (actualImage I b fit)).length := by
  unfold certificateWords
  simp only [List.length_append,output_fields_length]
  apply Nat.add_le_add_left
  unfold actualImage
  exact query_word_count_mono (List.finRange 10) bound

theorem zero_suffix_room : (certificateWords zeroSuffixImage).length+2<2^flatWidth := by
  have less := replacement_length_le flatInstance 4 flat_fits imageAt last_image_smaller
  have cap := (emit_buffer flatInstance 4 flat_fits).1.extent
  change (certificateWords (actualImage flatInstance 4 flat_fits)).length+2<2^flatWidth at cap
  change (certificateWords zeroSuffixImage).length≤_ at less
  omega

theorem blank_slot_suffix (w : Nat) :
    ∃ front : List (Word w), slotFields (blankSlot w)=front++[zeroWord w] := by
  refine ⟨(slotFields (blankSlot w)).take 21,?_⟩
  rfl

theorem flat_blank_slot_positive : 0<2*((Bridge.vertices flatInstance).length*(Bridge.vertices flatInstance).length) := by
  have h := (Bridge.sourceIndex flatInstance).isLt
  exact Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega))

theorem final_blank_ends_zero :
    ∃ front : List (Word flatWidth), queryWords finalBlank=front++[zeroWord _] := by
  let k := 2*((Bridge.vertices flatInstance).length*(Bridge.vertices flatInstance).length)
  have pk : 0<k := flat_blank_slot_positive
  obtain ⟨extra,last⟩ := blank_slot_suffix flatWidth
  let pre := List.replicate (k-1) (blankSlot flatWidth)
  have listEq : finalBlank.cells=pre++[blankSlot flatWidth] := by
    change List.replicate k (blankSlot flatWidth)=_
    have eq : k=(k-1)+1 := by omega
    conv => lhs; rw [eq]
    exact List.replicate_succ'
  refine ⟨headerFields finalBlank.hdr++pre.flatMap slotFields++extra,?_⟩
  simp [queryWords,listEq,last,List.append_assoc]

theorem zero_suffix_words :
    ∃ body : List (Word flatWidth), certificateWords zeroSuffixImage=body++[zeroWord _] := by
  let ids := (List.finRange 10).take 9
  have seq : List.finRange 10=ids++[(9 : Fin 10)] := by decide
  have fin : imageAt 9=finalBlank := by simp [imageAt]
  obtain ⟨ending,h⟩ := final_blank_ends_zero
  refine ⟨outputFields zeroSuffixImage.output++(ids.map imageAt).flatMap queryWords++ending,?_⟩
  unfold certificateWords zeroSuffixImage
  simp only [seq,List.map_append,List.map_cons,List.map_nil,List.flatMap_append,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,fin,h,List.append_assoc]

end Ohlc.WitnessVerifier