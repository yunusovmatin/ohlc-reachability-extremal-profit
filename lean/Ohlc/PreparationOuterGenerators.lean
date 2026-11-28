import Ohlc.PreparationGeneratorBounds

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

theorem live_work_retained (I : Instance) (C : Cache I) (l : Live) (mem : l∈(liveWork I C).value) :
    liveRetained I l := by
  rw [live_work_value,Preparation.live_options_agree] at mem
  exact (live_options_iff I l).mp mem

theorem source_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) : Dominates (factor I b) (sourceWork I C i) (sourceBits I C i) := by
  have base := address_factor I b
  have live := live_bits_sim I b fit C
  have flat := flat_bits_sim codeSize (addressWidth I) (factor I b) base
    (sourceInner I C i) (sourceInnerBits I C i) (liveWork I C).value
    (fun l hl => source_inner_bits_sim I b fit C i hi l (live_work_retained I C l hl))
    (by
      intro l hl e he
      have ret := live_work_retained I C l hl
      rw [source_inner_bits_value,source_inner_value,C.critical_eq] at he
      have ordinary : e∈Weighted.sourceChoices I i :=
        List.mem_flatMap.mpr ⟨l,(live_options_iff I l).mpr ret,he⟩
      exact code_cell I b fit e (source_choice_fields I i hi e ordinary))
  refine ⟨source_bits_value I C i,?_⟩
  have lb := live.2
  have fb := flat.2
  dsimp only [sourceBits,sourceWork]
  rw [live_bits_value]
  simp only [Nat.mul_add] at ⊢
  omega

theorem source_cells (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) : ∀e∈(sourceWork I C i).value,codeSize e+4*addressWidth I+4≤factor I b := by
  intro e he
  rw [source_work_value,source_choices_agree] at he
  exact code_cell I b fit e (source_choice_fields I i hi e he)

theorem repeat_cells (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) : ∀e∈(repeatWork I C i).value,codeSize e+4*addressWidth I+4≤factor I b := by
  intro e he
  rw [repeat_work_value,repeat_choices_agree] at he
  exact code_cell I b fit e (repeat_choice_fields I i hi e he)

theorem candle_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (i : Nat) (hi : i<N I) : Dominates (factor I b) (candleWork I C i) (candleBits I C i) := by
  have base := address_factor I b
  have s := (source_bits_sim I b fit C i hi).2
  have r := (repeat_bits_sim I b fit C i hi).2
  have f := (literal_bits_sim codeSize (addressWidth I) (factor I b) (by omega)
    [Code.finishWaiting i] (by
      intro e he
      have eq : e=.finishWaiting i := by simpa using he
      subst e
      exact code_cell I b fit (.finishWaiting i) hi)).2
  have rf := append_bits_bound codeSize (addressWidth I) (factor I b) (by omega)
    (repeatWork I C i).value [Code.finishWaiting i] (repeat_cells I b fit C i hi)
  have out := append_bits_bound codeSize (addressWidth I) (factor I b) (by omega)
    (sourceWork I C i).value ((repeatWork I C i).value++[Code.finishWaiting i]) (source_cells I b fit C i hi)
  refine ⟨candle_bits_value I C i,?_⟩
  dsimp only [candleBits,candleWork]
  simp only [repeat_bits_value,source_bits_value,literal_bits_value,literal_value,append_bits_value,append_value]
  rw [append_charge,append_charge]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc,Nat.mul_left_comm (factor I b) 2] at rf out ⊢
  omega

theorem candles_range_fields (I : Instance) (C : Cache I) (e : Code)
    (mem : e∈(flatWork (candleWork I C) (rangeWork C.size).value).value) : CodeFields I e := by
  rw [flat_value,range_value] at mem
  obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp mem
  rw [candle_work_value,candle_choices_agree] at he
  exact candle_choice_fields I i (by have h := List.mem_range.mp hi; rw [C.size_eq] at h; exact h) e he

theorem candidates_bits_sim (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    Dominates (factor I b) (candidatesWork I C c) (candidatesBits I C c) := by
  have base := address_factor I b
  have range := range_bits_sim I b C.size (by rw [C.size_eq]; omega)
  have body : ∀i∈(rangeWork C.size).value,Dominates (factor I b) (candleWork I C i) (candleBits I C i) := by
    intro i hi
    rw [range_value] at hi
    apply candle_bits_sim I b fit C i
    have h := List.mem_range.mp hi
    rw [C.size_eq] at h
    exact h
  have candles := flat_bits_sim codeSize (addressWidth I) (factor I b) base (candleWork I C) (candleBits I C)
    (rangeWork C.size).value body (by
      intro i hi e he
      rw [range_value] at hi
      rw [candle_bits_value,candle_work_value,candle_choices_agree] at he
      have h := List.mem_range.mp hi
      rw [C.size_eq] at h
      exact code_cell I b fit e (candle_choice_fields I i h e he))
  have live := live_bits_sim I b fit C
  have markCells : ∀l∈(liveWork I C).value,codeSize (.marking l)+4*addressWidth I+4≤factor I b :=
    fun l hl => code_cell I b fit (.marking l) (live_work_retained I C l hl)
  have marks := map_bits_sim codeSize (addressWidth I) (factor I b) base
    (fun l => (⟨Code.marking l,1⟩ : Work Code)) (fun l => makeBits codeSize (addressWidth I) (.marking l))
    (liveWork I C).value (fun l hl => make_bits_sim _ _ _ _ (markCells l hl)) (fun l hl => markCells l hl)
  have pad : (if mayPad c then literalBits codeSize (addressWidth I) [Code.padding c.terminal]
      else literalBits codeSize (addressWidth I) []).bitOperations≤
      factor I b*(if mayPad c then literal [Code.padding c.terminal] else literal []).charge := by
    cases flag : mayPad c
    · exact (literal_bits_sim _ _ _ (by omega) [] (by simp)).2
    · exact (literal_bits_sim _ _ _ (by omega) [Code.padding c.terminal] (by
        intro e he
        have eq : e=.padding c.terminal := by simpa using he
        subst e
        exact code_cell I b fit _ trivial)).2
  have firstCells : ∀e∈(flatWork (candleWork I C) (rangeWork C.size).value).value,
      codeSize e+4*addressWidth I+4≤factor I b :=
    fun e he => code_cell I b fit e (candles_range_fields I C e he)
  have first := append_bits_bound codeSize (addressWidth I) (factor I b) (by omega)
    (flatWork (candleWork I C) (rangeWork C.size).value).value
    (mapWork (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value).value firstCells
  have totalCells : ∀e∈(flatWork (candleWork I C) (rangeWork C.size).value).value++
      (mapWork (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value).value,
      codeSize e+4*addressWidth I+4≤factor I b := by
    intro e he
    rcases List.mem_append.mp he with ordinary | marking
    · exact firstCells e ordinary
    · rw [map_value] at marking
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp marking
      exact markCells l hl
  have last := append_bits_bound codeSize (addressWidth I) (factor I b) (by omega)
    ((flatWork (candleWork I C) (rangeWork C.size).value).value++
      (mapWork (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value).value)
    (if mayPad c then [Code.padding c.terminal] else []) totalCells
  refine ⟨candidates_bits_value I C c,?_⟩
  have r := range.2
  have cd := candles.2
  have lv := live.2
  have mk := marks.2
  dsimp only [candidatesBits,candidatesWork]
  simp only [live_bits_value,range_bits_value,range_value] at cd mk ⊢
  simp only [literal_bits_value,literal_value,append_bits_value,append_value] at ⊢
  have fv : (flatBits codeSize (addressWidth I) (candleBits I C) (List.range C.size)).value=
      (flatWork (candleWork I C) (List.range C.size)).value := by simp only [flat_bits_value,flat_value,candle_bits_value]
  have mv : (mapBits codeSize (addressWidth I) (fun l => makeBits codeSize (addressWidth I) (.marking l))
      (liveWork I C).value).value=
      (mapWork (fun l => (⟨Code.marking l,1⟩ : Work Code)) (liveWork I C).value).value := by
    simp only [map_bits_value,map_value,makeBits]
  rw [fv,mv,append_charge,append_charge]
  simp only [append_value,List.length_append,Nat.mul_add,Nat.mul_one,Nat.mul_assoc,
    Nat.mul_left_comm (factor I b) 2,range_value] at first last ⊢
  cases flag : mayPad c <;>
    simp only [flag,Bool.false_eq_true,if_false,if_true,literal_bits_value] at pad last ⊢ <;> omega

theorem padded_generation_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    (candidatesBits I C c).bitOperations≤factor I b*(400*((C.size+1)*((C.critical.length+1)*(C.critical.length+1)))) :=
  Nat.le_trans (candidates_bits_sim I b fit C c).2 (Nat.mul_le_mul_left _ (candidates_work_charge I C c))

end PrepareBit
end Ohlc
