import Ohlc.ArenaCodeEncoding

set_option autoImplicit false
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

theorem global_large (I : Instance) (b : Nat) : 12<2^(globalWidth I b) := by
  have h := Nat.pow_le_pow_right (by decide : 0<2)
    (show 4≤globalWidth I b by dsimp only [globalWidth]; omega)
  change 16≤2^(globalWidth I b) at h
  omega

theorem global_index_capacity (I : Instance) (b : Nat) : N I+3<2^(globalWidth I b) := by
  have cap := global_cubic_capacity I b
  have a : N I+1≤(N I+1)^3 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤3 by decide)
  omega

theorem critical_word_fits (I : Instance) (b : Nat) (fit : InputFits I b) (z : Int)
    (mem : z∈I.critical) : Fits (globalWidth I b) (.finite z) := by
  have small := critical_magnitude I b fit z mem
  have exp := global_width_covers_price I b
  have strict := Nat.pow_lt_pow_right (by decide : 1<2) (show b<globalWidth I b by omega)
  exact Nat.lt_of_le_of_lt small strict

theorem zero_word_fits (q : Nat) : Fits q (.finite 0) := Nat.two_pow_pos q

theorem retained_word_fits (I : Instance) (b : Nat) (fit : InputFits I b) (l : Live)
    (ret : liveRetained I l) : Fits (globalWidth I b) (.finite (livePeak l)) := by
  cases l with
  | waiting => exact zero_word_fits _
  | active h => exact critical_word_fits I b fit h ret

theorem generated_code_fits (I : Instance) (b : Nat) (fit : InputFits I b)
    (e : Code) (fields : CodeFields I e) : CodeFits (globalWidth I b) e := by
  have capacity := global_index_capacity I b
  have zero := zero_word_fits (globalWidth I b)
  cases e with
  | noStop i l => exact ⟨by have h := fields.1; dsimp only [codeIndex]; omega,
      retained_word_fits I b fit l fields.2,zero⟩
  | firstLoss i l f | firstDisable i l f =>
    exact ⟨by have h := fields.1; dsimp only [codeIndex]; omega,
      retained_word_fits I b fit l fields.2.1,critical_word_fits I b fit f fields.2.2⟩
  | repeatLoss i z f | repeatDisable i z f | finishActive i z f =>
    exact ⟨by have h := fields.1; dsimp only [codeIndex]; omega,zero,
      critical_word_fits I b fit f fields.2⟩
  | finishWaiting i => exact ⟨by change i<N I at fields; dsimp only [codeIndex]; omega,zero,zero⟩
  | marking l => exact ⟨by dsimp only [codeIndex]; omega,retained_word_fits I b fit l fields,zero⟩
  | padding t => exact ⟨by cases t <;> dsimp only [codeIndex,terminalNumber] <;> omega,zero,zero⟩

theorem actual_codes_fit (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    ∀e∈(candidatesBits I C c).value,CodeFits (globalWidth I b) e := by
  intro e mem
  exact generated_code_fits I b fit e (actual_candidate_fields I C c e mem)

end Arena
end Ohlc
