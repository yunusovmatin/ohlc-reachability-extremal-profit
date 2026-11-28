import Ohlc.PreparationCacheBounds

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

theorem cache_bit_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
    (cacheBits I).bitOperations≤20000*(N I+1)*(wordBudget I b)^2 := by
  let a := addressWidth I
  let w := wordBudget I b
  have address : a≤w := by dsimp [a,w,addressWidth,wordBudget]; omega
  have positive : 1≤w := budget_positive I b
  have room : b+4≤w := by dsimp [w,wordBudget]; omega
  have bw : b≤w := by omega
  have control := square_controls w positive
  have fields : ∀c∈I.bars,intWidth c.O≤w ∧ intWidth c.H≤w ∧ intWidth c.L≤w ∧ intWidth c.C≤w := by
    intro c hc
    have all : ∀p∈[c.O,c.H,c.L,c.C],intWidth p≤w := by
      intro p hp
      exact Nat.le_trans (fit.2.2 p (List.mem_flatMap.mpr ⟨c,hc,hp⟩)) bw
    exact ⟨all _ (by simp),all _ (by simp),all _ (by simp),all _ (by simp)⟩
  have observed := observed_bits_bound a w address positive I.bars fields
  have high := high_bits_bound a w address positive I.first.H I.rest
    (fields I.first List.mem_cons_self).2.1
    (fun c hc => (fields c (List.mem_cons_of_mem I.first hc)).2.1)
  have ps : ∀p∈(observedBits a I.bars).value,p.natAbs≤2^b := by
    rw [observed_bits_value,observed_value]
    exact fun p hp => Nat.le_of_lt (input_observed_magnitude I b fit p hp)
  have raw := raw_bits_bound a b w address room I.params.E I.params.d
    (Nat.le_of_lt (input_entry_magnitude I b fit)) (Nat.le_of_lt (input_distance_magnitude I b fit))
    (observedBits a I.bars).value ps
  have rawWidths : ∀x∈(rawBits a I.params.E I.params.d (observedBits a I.bars).value).value,intWidth x≤w := by
    rw [raw_bits_value,raw_value,observed_bits_value,observed_value]
    exact fun x hx => Nat.le_trans (raw_critical_width I b fit x hx) room
  have highWidth : intWidth (highBits a I.first.H I.rest).value≤w :=
    high_bits_width a w I.first.H I.rest (fields I.first List.mem_cons_self).2.1
      (fun c hc => (fields c (List.mem_cons_of_mem I.first hc)).2.1)
  have clip := clipped_bits_bound a w address positive I.params.E (highBits a I.first.H I.rest).value
    (Nat.le_trans fit.1 bw) highWidth (rawBits a I.params.E I.params.d (observedBits a I.bars).value).value rawWidths
  have size := length_bits_bound a w address positive I.bars
    (Nat.le_trans (candle_count_width I) (by dsimp [w,wordBudget]; omega))
  have ew := Nat.le_trans fit.1 bw
  have dw := Nat.le_trans fit.2.1 bw
  have kw : natWidth I.params.K≤w := by rw [quota_width]; dsimp [w,wordBudget]; omega
  rw [observed_bits_value,observed_value,observed_prices_length] at raw
  rw [raw_bits_value,raw_value,observed_bits_value,observed_value,raw_length,observed_prices_length] at clip
  have rest : I.rest.length+1=N I := rfl
  rw [rest] at high
  change (observedBits a I.bars).bitOperations≤100*(N I+1)*w^2 at observed
  change (lengthBits a I.bars).bitOperations≤100*(N I+1)*w^2 at size
  dsimp only [cacheBits]
  change (lengthBits a I.bars).bitOperations+(observedBits a I.bars).bitOperations+
    (highBits a I.first.H I.rest).bitOperations+
    (rawBits a I.params.E I.params.d (observedBits a I.bars).value).bitOperations+
    (clippedBits a I.params.E (highBits a I.first.H I.rest).value
      (rawBits a I.params.E I.params.d (observedBits a I.bars).value).value).bitOperations+
    intFieldBits I.params.E+intFieldBits I.params.d+natFieldBits I.params.K+10*a+20≤20000*(N I+1)*w^2
  dsimp only [intFieldBits,natFieldBits]
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at observed high raw clip size ⊢
  have timesfour : (4*N I)*w^2=4*(N I*w^2) := by ac_rfl
  have sixfour : (6*(4*N I))*w^2=24*(N I*w^2) := by
    calc
      _=(6*4)*(N I*w^2) := by ac_rfl
      _=_ := rfl
  try simp only [timesfour,sixfour] at raw clip
  simp only [observed_bits_value,observed_value,raw_bits_value,raw_value,N] at *
  dsimp only [a,w] at *
  omega

theorem word_budget_linear (I : Instance) (b : Nat) (fit : InputFits I b) :
    wordBudget I b≤20*combinedWidth I b := by
  have input := input_width_positive I b fit
  have quota := quota_depth_positive I.params
  rw [←ceil_log2_quota] at quota
  have count := count_log_positive I
  dsimp only [wordBudget,combinedWidth]
  omega

theorem cache_bit_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) :
    (cacheBits I).bitOperations≤8000000*(N I+1)*(combinedWidth I b)^2 := by
  have base := cache_bit_cost I b fit
  have square := Nat.pow_le_pow_left (word_budget_linear I b fit) 2
  rw [Nat.mul_pow] at square
  have scaled := Nat.mul_le_mul_left (20000*(N I+1)) square
  have eq : (20000*(N I+1))*((20^2)*(combinedWidth I b)^2)=8000000*(N I+1)*(combinedWidth I b)^2 := by
    simp only [Nat.reducePow]
    calc
      _=(20000*400)*(N I+1)*(combinedWidth I b)^2 := by ac_rfl
      _=_ := rfl
  rw [eq] at scaled
  exact Nat.le_trans base scaled

end PrepareBit
end Ohlc
