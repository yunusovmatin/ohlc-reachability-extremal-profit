import Final93.Results
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
namespace Ohlc.Final93
open Storage Bit Arena Tropical Weighted Total WitnessCertificate WitnessFinish Witness WitnessIntegration GuardedVerifier StoredNodes CompleteVerifier

def EmittedQueryExact (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10)
    (a : QueryImage (globalWidth I b+1)) : Prop :=
  let c := TenStore.componentAt i
  let neg := TenStore.signAt i
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  QueryExact (widened_large (global_large I b)) i d (budget I.params c) a

def WireFacts (I : Instance) (b : Nat) (fit : InputFits I b) : Prop :=
  let e := emit I b fit
  let p := actualImage I b fit
  let send := emittedHandoff I b fit e
  let w := globalWidth I b+1
  let m := send.value.words.size
  e.witness=construct I b fit ∧
  e.bitOperations≤2100000000000000000*budgetFactor I b ∧
  BufferRep e.buffer.heap e.buffer.value (certificateWords p) ∧
  e.buffer.heap.next=2 ∧ e.buffer.heap.allocatedWords=m+2 ∧
  send.value=emittedInput I b fit ∧ send.value.claim=e.buffer.value ∧
  BoundaryOK send.value ∧ send.value.words.toList=certificateWords p ∧
  send.value.claim.length.val=m ∧ m+2<2^w ∧
  parse (widened_large (global_large I b)) (wordStream send.value.words.toList)=some p ∧
  parsePacked (widened_large (global_large I b)) send.value.words.toList=some p ∧
  TenStore.packetValue p.output.results=e.witness.value ∧
  (∃ len : p.queries.length=10, ∀ i : Fin 10,
    EmittedQueryExact I b fit i (p.queries[i.val]'(by rw [len];exact i.isLt))) ∧
  w≤81*combinedWidth I b ∧
  m≤1500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1) ∧
  (wordStream send.value.words.toList).length=m*w ∧
  (wordStream send.value.words.toList).length≤
    121500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b ∧
  send.bitOperations≤(configuration I b).bitOperations+(30*m+50)*fee w ∧
  (Gate5.run I b fit send.value).value=true ∧
  (Gate5.run I b fit send.value).bitOperations≤
    22000000000000000000*(N I+w+1500*volume I+2)^9

attribute [local irreducible] emit actualImage construct Gate5.run

theorem wire_facts (I : Instance) (b : Nat) (fit : InputFits I b) : WireFacts I b fit := by
  let p := actualImage I b fit
  let e := emit I b fit
  let t := emittedHandoff I b fit e
  let w := globalWidth I b+1
  have shape : e.witness=construct I b fit := (serialized_codec_root I b fit).1
  obtain ⟨source,descriptor,words,safe,next,allocated,copy⟩ := actual_handoff I b fit
  obtain ⟨_,gain,queries,bitlen⟩ := stored_codec_root I b fit
  have count : t.value.words.size=(certificateWords p).length := by
    simpa only [Array.length_toList] using congrArg List.length words
  have wp : w≤81*combinedWidth I b := by
    have h := global_width_linear I b
    have n := count_log_positive I
    have L : 1≤combinedWidth I b := by unfold combinedWidth;omega
    change globalWidth I b+1≤_
    omega
  have m := ten_query_words I b fit
  change (certificateWords p).length≤_ at m
  rw [←count] at m
  have parseBack : parse (widened_large (global_large I b)) (wordStream t.value.words.toList)=some p := by
    rw [words]
    exact (serialized_codec_root I b fit).2.2.2.2.1
  have packed : parsePacked (widened_large (global_large I b)) t.value.words.toList=some p := by
    rw [parse_packed_exact]
    exact parseBack
  have ten : p.queries.length=10 := by
    change (actualImage I b fit).queries.length=10
    rw [actualImage.eq_def]
    simp only [List.length_map,List.length_finRange]
  have read (i : Fin 10) :
      p.queries[i.val]'(by rw [ten];exact i.isLt)=routedQuery I b fit (construct I b fit) rfl i := by
    change p.queries[i.val]'(by rw [ten];exact i.isLt)=_
    have form : p.queries=(List.finRange 10).map (routedQuery I b fit (construct I b fit) rfl) := by
      dsimp only [p]
      rw [actualImage.eq_def]
    have z := congrArg (fun (xs : List (QueryImage w))=>xs[i.val]?) form
    have bound : i.val<((List.finRange 10).map (routedQuery I b fit (construct I b fit) rfl)).length := by
      rw [List.length_map,List.length_finRange]
      exact i.isLt
    change p.queries[i.val]?=((List.finRange 10).map (routedQuery I b fit (construct I b fit) rfl))[i.val]? at z
    rw [List.getElem?_eq_getElem (show i.val<p.queries.length by rw [ten];exact i.isLt),
      List.getElem?_eq_getElem bound,List.getElem_map,List.getElem_finRange] at z
    exact Option.some.inj z
  have verified := Gate5.complete_stored_guarded_root I b fit t.value
  have accept : (Gate5.run I b fit t.value).value=true := by rw [source]; exact verified.2.2.2.2.2.2.2.1
  have charge := verified.2.1
  have within : t.value.words.size≤1500*volume I := by
    simpa only [volume,Nat.mul_assoc] using m
  have upper := Nat.mul_le_mul_left 22000000000000000000
    (Nat.pow_le_pow_left (show N I+w+t.value.words.size+2≤N I+w+1500*volume I+2 by omega) 9)
  refine ⟨shape,(serialized_codec_root I b fit).2.2.2.2.2,(emit_buffer I b fit).1,
    next,allocated,source,descriptor,safe,words,safe.2.1,?_,parseBack,packed,?_,?_,wp,m,?_,?_,copy,accept,
    Nat.le_trans charge upper⟩
  · have h:=safe.2.2
    rw [safe.2.1] at h
    exact h
  · rw [shape]
    exact gain
  · exact ⟨ten,fun i=>by rw [read i]; exact queries i⟩
  · rw [word_stream_length,Array.length_toList]
  · rw [words]
    exact bitlen

end Ohlc.Final93

