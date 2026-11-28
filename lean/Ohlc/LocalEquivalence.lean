import Ohlc.ActiveConstruction

set_option autoImplicit false

namespace Ohlc

theorem waiting_local_iff (P : Params) (b : Candle) (j : Nat)
    (ms : List Int) (out : Control) (quota : j<P.K) (opening : b.O<P.E) :
    (∃ path : CandlePath b, Effect P (.waiting j) path.ticks out ms) ↔
      WaitingSummary P b.L b.H b.C j ms out ∧ HighCovered P b.H ms out := by
  constructor
  · intro h
    obtain ⟨path,eff⟩ := h
    have valid : ValidAt P b.O ⟨.waiting j,0⟩ := ⟨quota,opening⟩
    have summary := waiting_summary_extraction P b.L b.H b.C b.O j 0 path.ticks
      valid path.units path.bounds path.closes
    have cover : HighCovered P b.H (exitPeaks P ⟨.waiting j,0⟩ path.ticks)
        (runTicks P ⟨.waiting j,0⟩ path.ticks).control :=
      candle_high_covered P b _ valid path
    rw [(eff 0).1,(eff 0).2] at summary cover
    exact ⟨summary,cover⟩
  · intro h
    exact waiting_candle_construction P b h.1 opening h.2

theorem active_local_iff (P : Params) (b : Candle) (j : Nat) (h : Int)
    (ms : List Int) (out : Control) (quota : 1≤j ∧ j≤P.K)
    (incoming : max P.E b.O ≤ h ∧ h-P.d<b.O) :
    (∃ path : CandlePath b, Effect P (.active j h) path.ticks out ms) ↔
      ActiveSummary P b.O b.L b.H b.C j h ms out ∧ HighCovered P b.H ms out := by
  constructor
  · intro he
    obtain ⟨path,eff⟩ := he
    have valid : ValidAt P b.O ⟨.active j h,0⟩ :=
      ⟨quota.1,quota.2,by omega,by omega,incoming.2⟩
    have summary := active_summary_extraction P b j h 0 path valid
    have cover : HighCovered P b.H (exitPeaks P ⟨.active j h,0⟩ path.ticks)
        (runTicks P ⟨.active j h,0⟩ path.ticks).control :=
      candle_high_covered P b _ valid path
    rw [(eff 0).1,(eff 0).2] at summary cover
    exact ⟨summary,cover⟩
  · intro he
    exact active_candle_construction P b j h he.1 incoming he.2

theorem disabled_local_iff (P : Params) (b : Candle) (j : Nat)
    (ms : List Int) (out : Control) :
    (∃ path : CandlePath b, Effect P (.disabled j) path.ticks out ms) ↔
      out = .disabled j ∧ ms = [] := by
  constructor
  · intro h
    obtain ⟨path,eff⟩ := h
    have he := eff 0
    rw [disabled_run_absorbs,disabled_exits_empty] at he
    exact ⟨he.1.symm,he.2.symm⟩
  · intro h
    obtain ⟨rfl,rfl⟩ := h
    refine ⟨canonicalCandlePath b,?_⟩
    intro R
    exact ⟨congrArg State.control (disabled_run_absorbs P j R _),
      disabled_exits_empty P j R _⟩

end Ohlc
