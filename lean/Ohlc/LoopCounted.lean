import Ohlc.LoopAdvanceFacts

set_option autoImplicit false
namespace Ohlc
namespace Loop

/-- Concrete tail-recursive control. Its higher-order argument is instantiated
    by the stored-arena tick; no typed code list is consumed here. -/
def counted {σ : Type} (step : σ → σ × Nat) (finish overhead : Nat) : Nat → σ → Nat → σ × Nat
  | 0,s,cost => (s,cost+finish)
  | n+1,s,cost => let moved:=step s
                 counted step finish overhead n moved.1 (cost+moved.2+overhead)

theorem counted_zero_state {σ : Type} (step : σ → σ × Nat) (finish overhead : Nat) (s : σ) (cost : Nat) :
    (counted step finish overhead 0 s cost).1=s := rfl

theorem counted_zero_cost {σ : Type} (step : σ → σ × Nat) (finish overhead : Nat) (s : σ) (cost : Nat) :
    (counted step finish overhead 0 s cost).2=cost+finish := rfl

theorem counted_succ_state {σ : Type} (step : σ → σ × Nat) (finish overhead n : Nat) (s : σ) (cost : Nat) :
    (counted step finish overhead (n+1) s cost).1=
      (counted step finish overhead n (step s).1 (cost+(step s).2+overhead)).1 := rfl

theorem counted_succ_cost {σ : Type} (step : σ → σ × Nat) (finish overhead n : Nat) (s : σ) (cost : Nat) :
    (counted step finish overhead (n+1) s cost).2=
      (counted step finish overhead n (step s).1 (cost+(step s).2+overhead)).2 := rfl

end Loop
end Ohlc
