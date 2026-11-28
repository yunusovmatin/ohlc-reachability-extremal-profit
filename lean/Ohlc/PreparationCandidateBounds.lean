import Ohlc.BitInputBounds

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

/-- Generator conditions only; no legality or fill hypothesis occurs here. -/
def CodeFields (I : Instance) : Code → Prop
  | .noStop i l => i<N I ∧ liveRetained I l
  | .firstLoss i l f | .firstDisable i l f => i<N I ∧ liveRetained I l ∧ f∈I.critical
  | .repeatLoss i _ f | .repeatDisable i _ f | .finishActive i _ f => i<N I ∧ f∈I.critical
  | .finishWaiting i => i<N I
  | .marking l => liveRetained I l
  | .padding _ => True

def VertexFields (I : Instance) : Vertex → Prop
  | .boundary i l => i≤N I ∧ liveRetained I l
  | .postLoss i _ => i<N I
  | .terminal _ => True

theorem source_choice_fields (I : Instance) (i : Nat) (hi : i<N I) (e : Code)
    (he : e∈Weighted.sourceChoices I i) : CodeFields I e := by
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp he
  have retained := (live_options_iff I l).mp hl
  rcases List.mem_cons.mp he with rfl | he
  · exact ⟨hi,retained⟩
  · obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
    simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl | rfl <;> exact ⟨hi,retained,hf⟩

theorem repeat_choice_fields (I : Instance) (i : Nat) (hi : i<N I) (e : Code)
    (he : e∈Weighted.repeatChoices I i) : CodeFields I e := by
  obtain ⟨f,hf,he⟩ := List.mem_flatMap.mp he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨hi,hf⟩

theorem candle_choice_fields (I : Instance) (i : Nat) (hi : i<N I) (e : Code)
    (he : e∈Weighted.candleChoices I i) : CodeFields I e := by
  rcases List.mem_append.mp he with hs | rest
  · exact source_choice_fields I i hi e hs
  · rcases List.mem_append.mp rest with hr | last
    · exact repeat_choice_fields I i hi e hr
    · have eq : e=.finishWaiting i := by simpa using last
      subst e; exact hi

theorem edge_candidate_fields (I : Instance) (e : Code) (he : e∈edgeCandidates I) : CodeFields I e := by
  rcases List.mem_append.mp he with candle | marking
  · obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp candle
    exact candle_choice_fields I i (List.mem_range.mp hi) e he
  · obtain ⟨l,hl,rfl⟩ := List.mem_map.mp marking
    exact (live_options_iff I l).mp hl

theorem padded_candidate_fields (I : Instance) (c : Component) (e : Code)
    (he : e∈paddedCandidates I c) : CodeFields I e := by
  rcases List.mem_append.mp he with ordinary | padding
  · exact edge_candidate_fields I e ordinary
  · by_cases pad : mayPad c=true
    · simp only [if_pos pad,List.mem_cons,List.not_mem_nil,or_false] at padding
      subst e; trivial
    · simp only [if_neg pad,List.not_mem_nil] at padding

theorem measured_candidate_fields (I : Instance) (C : Cache I) (c : Component) (e : Code)
    (he : e∈(candidatesWork I C c).value) : CodeFields I e := by
  rw [candidates_work_value,candidates_agree] at he
  exact padded_candidate_fields I c e he

theorem vertex_candidate_fields (I : Instance) (v : Vertex) (hv : v∈Weighted.vertexCandidates I) :
    VertexFields I v := by
  rcases List.mem_append.mp hv with boundary | rest
  · obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp boundary
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hv
    exact ⟨by have h := List.mem_range.mp hi; omega,(live_options_iff I l).mp hl⟩
  · rcases List.mem_append.mp rest with post | terminal
    · obtain ⟨i,hi,hv⟩ := List.mem_flatMap.mp post
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl | rfl <;> exact List.mem_range.mp hi
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at terminal
      rcases terminal with rfl | rfl | rfl <;> trivial

theorem measured_vertex_fields (I : Instance) (C : Cache I) (v : Vertex)
    (hv : v∈(vertexWork I C).value) : VertexFields I v := by
  rw [vertex_work_value,vertex_candidates_agree] at hv
  exact vertex_candidate_fields I v hv

def livePrices : Live → List Int
  | .waiting => []
  | .active h => [h]

def codePrices : Code → List Int
  | .noStop _ l | .marking l => livePrices l
  | .firstLoss _ l f | .firstDisable _ l f => f::livePrices l
  | .repeatLoss _ _ f | .repeatDisable _ _ f | .finishActive _ _ f => [f]
  | _ => []

def codeIndices : Code → List Nat
  | .noStop i _ | .firstLoss i _ _ | .firstDisable i _ _ | .repeatLoss i _ _ |
    .repeatDisable i _ _ | .finishActive i _ _ | .finishWaiting i => [i]
  | _ => []

theorem retained_prices (I : Instance) (l : Live) (retained : liveRetained I l)
    (x : Int) (hx : x∈livePrices l) : x∈I.critical := by
  cases l with
  | waiting => simp [livePrices] at hx
  | active h =>
    have eq : x=h := by simpa only [livePrices,List.mem_cons,List.not_mem_nil,or_false] using hx
    simpa only [eq] using retained

theorem candidate_prices (I : Instance) (e : Code) (fields : CodeFields I e)
    (x : Int) (hx : x∈codePrices e) : x∈I.critical := by
  cases e with
  | noStop i l => exact retained_prices I l fields.2 x hx
  | marking l => exact retained_prices I l fields x hx
  | firstLoss i l f | firstDisable i l f =>
    rcases List.mem_cons.mp hx with rfl | tail
    · exact fields.2.2
    · exact retained_prices I l fields.2.1 x tail
  | repeatLoss i z f | repeatDisable i z f | finishActive i z f =>
    have eq : x=f := by simpa only [codePrices,List.mem_cons,List.not_mem_nil,or_false] using hx
    simpa only [eq] using fields.2
  | finishWaiting i | padding t => simp [codePrices] at hx

theorem candidate_indices (I : Instance) (e : Code) (fields : CodeFields I e)
    (i : Nat) (hi : i∈codeIndices e) : i<N I := by
  cases e <;> simp only [codeIndices,List.mem_cons,List.not_mem_nil,or_false] at hi
  all_goals first | contradiction | (subst i; exact fields.1) | (subst i; exact fields)

theorem generated_price_width (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (e : Code) (mem : e∈(candidatesWork I C c).value) (x : Int) (hx : x∈codePrices e) :
    intWidth x≤b+4 := by
  have critical := candidate_prices I e (measured_candidate_fields I C c e mem) x hx
  have bound := critical_magnitude I b fit x critical
  apply small_price_width
  omega

theorem generated_index_width (I : Instance) (C : Cache I) (c : Component) (e : Code)
    (mem : e∈(candidatesWork I C c).value) (i : Nat) (hi : i∈codeIndices e) : natWidth i≤countLog I+1 :=
  Nat.le_trans (nat_width_mono (Nat.le_of_lt (candidate_indices I e (measured_candidate_fields I C c e mem) i hi)))
    (candle_count_width I)

end PrepareBit
end Ohlc
