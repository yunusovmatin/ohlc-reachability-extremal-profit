import WitnessCertificate.Actual
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Total Witness WitnessSchedule WitnessFinish WitnessIntegration
attribute [local irreducible] construct ProvenancePass.complete WitnessIntegration.sourceOf

theorem actual_roundtrip (I : Instance) (b : Nat) (fit : InputFits I b) :
    parse (widened_large (global_large I b)) (actualBits I b fit)=some (actualImage I b fit) := by
  unfold actualBits actualImage
  let out := construct I b fit
  let p := readOutput (global_large I b) (StoredPreparation.record_space I b) out
  let f := routedQuery I b fit out rfl
  exact certificate_roundtrip (widened_large (global_large I b)) p f
    (read_output_exact (global_large I b) _ _ out (construct_rep I b fit)).1
    (query_image_valid I b fit)

theorem actual_query_cell_count (I : Instance) (b : Nat) (fit : InputFits I b) (i : Fin 10) :
    (routedQuery I b fit (construct I b fit) rfl i).cells.length≤
      6*(ceilLog2 (I.params.K+1)+1)*((Bridge.vertices I).length*(Bridge.vertices I).length) := by
  rw [routed_query_eq]
  let c := TenStore.componentAt i
  let neg := TenStore.signAt i
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  let t := budget I.params c
  have h := constructed_query_exact I b fit i
  have bound := core_layers d t
  have depth := PowerStore.depth_budget I t (budget_le_quota I.params c)
  rw [h.length,h.stages,congrArg (fun n => n*n) r.canonical]
  have lt : (core d t).pool.layers.length+2≤6*(ceilLog2 (I.params.K+1)+1) := by omega
  exact Nat.mul_le_mul_right _ lt

theorem sum_bounded {α : Type} (l : List α) (f : α → Nat) (M : Nat) (bound : ∀ x∈l,f x≤M) :
    (l.map f).sum≤l.length*M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    have next := ih (fun a ha => bound a (by simp [ha]))
    have one := bound x (by simp)
    omega

theorem slot_payload_length {w : Nat} (l : List (SlotPacket w)) :
    (l.flatMap slotFields).length=22*l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons,slot_fields_length,ih,Nat.mul_add,Nat.add_comm]

theorem query_words_length {w : Nat} (img : QueryImage w) :
    (queryWords img).length=15+22*img.cells.length := by
  rw [queryWords,List.length_append,header_fields_length,slot_payload_length]

theorem ten_query_words (I : Instance) (b : Nat) (fit : InputFits I b) :
    (certificateWords (actualImage I b fit)).length≤
      1500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1) := by
  let v := (Bridge.vertices I).length
  let k := ceilLog2 (I.params.K+1)+1
  let f := routedQuery I b fit (construct I b fit) rfl
  have each (i : Fin 10) : (queryWords (f i)).length≤15+22*(6*k*(v*v)) := by
    rw [query_words_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 22 (actual_query_cell_count I b fit i)) 15
  have tally := sum_bounded (List.finRange 10) (fun i => (queryWords (f i)).length) _ (fun i _ => each i)
  simp only [List.length_finRange] at tally
  change (outputFields _++((List.finRange 10).map f).flatMap queryWords).length≤1500*(v+1)^2*k
  rw [List.length_append,output_fields_length,List.length_flatMap,List.map_map]
  have kp : 1≤k := by dsimp only [k]; omega
  have p : 1≤(v+1)^2*k := Nat.mul_le_mul (Nat.one_le_pow 2 (v+1) (by omega)) kp
  have m : v*v≤(v+1)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have r := Nat.mul_le_mul_right k m
  let S := ((List.finRange 10).map (fun i => (queryWords (f i)).length)).sum
  have plus : 10*(15+22*(6*k*(v*v)))=150+1320*(v*v*k) := by
    rw [Nat.mul_add]
    have h : 10*(22*(6*k*(v*v)))=(10*22*6)*(v*v*k) := by ac_rfl
    rw [h]
  have tl : S≤150+1320*(v*v*k) := by rw [←plus]; exact tally
  change 16+S≤1500*(v+1)^2*k
  rw [Nat.mul_assoc]
  omega

theorem scale_words (D L : Nat) : (1500*D)*(81*L)=121500*D*L := by
  rw [←show (1500*81:Nat)=121500 by decide]
  ac_rfl

theorem certificate_size (I : Instance) (b : Nat) (fit : InputFits I b) :
    (actualBits I b fit).length≤
      121500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b := by
  let D := ((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)
  let L := combinedWidth I b
  have pos : 1≤L := by
    have d := count_log_positive I
    dsimp only [L,combinedWidth]
    omega
  have w : globalWidth I b+1≤81*L := by
    have h := global_width_linear I b
    omega
  have a : (certificateWords (actualImage I b fit)).length≤1500*D := by
    simpa only [D,Nat.mul_assoc] using ten_query_words I b fit
  have len : (actualBits I b fit).length=(certificateWords (actualImage I b fit)).length*(globalWidth I b+1) :=
    word_stream_length (certificateWords (actualImage I b fit))
  calc
    _=(certificateWords (actualImage I b fit)).length*(globalWidth I b+1) := len
    _≤(1500*D)*(81*L) := Nat.mul_le_mul a w
    _=121500*D*L := scale_words D L
    _=121500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b := by
      change 121500*D*L=121500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)*L
      exact congrArg (fun x => x*L) (Nat.mul_assoc 121500 _ _).symm

/-- The actual input yields a checked wire-format round trip. The slot
    semantics identify every decoded node with the existing selected pool. -/
theorem stored_codec_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := construct I b fit
    let p := actualImage I b fit
    parse (widened_large (global_large I b)) (actualBits I b fit)=some p ∧
    TenStore.packetValue p.output.results=out.value ∧
    (∀ i : Fin 10,
      let c := TenStore.componentAt i
      let neg := TenStore.signAt i
      let r := ProvenancePass.complete I b fit c true neg
      let d := sourceOf I b fit c r (complete_room I b fit c true neg)
      QueryExact (widened_large (global_large I b)) i d (budget I.params c)
        (routedQuery I b fit out rfl i)) ∧
    (actualBits I b fit).length≤
      121500*((Bridge.vertices I).length+1)^2*(ceilLog2 (I.params.K+1)+1)*combinedWidth I b := by
  refine ⟨actual_roundtrip I b fit,?_,?_,certificate_size I b fit⟩
  · exact (read_output_exact (global_large I b) _ _ _ (construct_rep I b fit)).2.1
  · intro i
    dsimp only
    rw [routed_query_eq]
    exact constructed_query_exact I b fit i

end Ohlc.WitnessCertificate
