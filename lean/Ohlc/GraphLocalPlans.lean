import Ohlc.GraphPadding
import Ohlc.LocalEquivalence

set_option autoImplicit false

namespace Ohlc
namespace Weighted

inductive Finish where
  | live (mode : Live)
  | disabled (kind : Terminal)
  deriving DecidableEq, Repr

def Finish.control (f : Finish) (completed : Nat) : Control :=
  match f with
  | .live l => l.control completed
  | .disabled _ => .disabled completed

def endQuota (P : Params) (completed : Nat) : Finish → Prop
  | .live _ => completed<P.K
  | .disabled .nonloss => completed≤P.K
  | .disabled .loss => completed=P.K
  | .disabled .live => False

/-- A single candle's post-loss edge grammar. Global walk factorisation is separate. -/
inductive PostPlan (P : Params) (b : Candle) (S : List Int) :
    Bool → List Int → Finish → Prop where
  | waiting (close : b.C<P.E) : PostPlan P b S true [] (.live .waiting)
  | active (z : Bool) (h : Int) (critical : h∈S)
      (high : P.E≤b.H)
      (bounds : max P.E b.C≤h ∧ h≤min b.H (b.C+P.d-1))
      (supplied : z=true ∨ h=b.H) : PostPlan P b S z [] (.live (.active h))
  | loss (z : Bool) (f : Int) (fs : List Int) (out : Finish)
      (critical : f∈S) (domain : newDomain P b f) (losing : f<P.E+P.d)
      (tail : PostPlan P b S (z || decide (f=b.H)) fs out) :
      PostPlan P b S z (f::fs) out
  | disable (z : Bool) (f : Int) (critical : f∈S) (domain : newDomain P b f) :
      PostPlan P b S z [f] (.disabled (exitTerminal P f))

inductive CandlePlan (P : Params) (b : Candle) (S : List Int) (l : Live) :
    List Int → Finish → Prop where
  | noStop (guard : noStopGuard P b l) :
      CandlePlan P b S l [] (.live (noStopTarget P b l))
  | loss (f : Int) (fs : List Int) (out : Finish)
      (critical : f∈S) (domain : firstDomain P b l f) (losing : f<P.E+P.d)
      (tail : PostPlan P b S (firstHigh b l f) fs out) :
      CandlePlan P b S l (f::fs) out
  | disable (f : Int) (critical : f∈S) (domain : firstDomain P b l f) :
      CandlePlan P b S l [f] (.disabled (exitTerminal P f))

theorem disabling_end_quota (P : Params) (c : Nat) (f : Int)
    (quota : endQuota P (c+1) (.disabled (exitTerminal P f))) :
    c<P.K ∧ afterExit P (c+1) f=.disabled (c+1) := by
  by_cases he : P.E+P.d≤f
  · simp only [exitTerminal,if_pos he,endQuota] at quota
    exact ⟨by omega,nonloss_exit_disables P _ f (by omega)⟩
  · simp only [exitTerminal,if_neg he,endQuota] at quota
    refine ⟨by omega,?_⟩
    rw [quota]
    simp [afterExit]

theorem post_initial_quota (P : Params) (b : Candle) (S : List Int)
    {z : Bool} {ms : List Int} {out : Finish} (plan : PostPlan P b S z ms out)
    (c : Nat) (quota : endQuota P (c+ms.length) out) : c<P.K := by
  induction plan generalizing c with
  | waiting close => exact quota
  | active z h critical high bounds supplied => exact quota
  | loss z f fs out critical domain losing tail ih =>
    have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
    have ht : endQuota P (c+1+fs.length) out := by rw [eq]; exact quota
    have hh := ih (c+1) ht
    omega
  | disable z f critical domain =>
    exact (disabling_end_quota P c f quota).1

theorem post_plan_summary (P : Params) (b : Candle) (S : List Int)
    {z : Bool} {ms : List Int} {out : Finish} (plan : PostPlan P b S z ms out)
    (c : Nat) (quota : endQuota P (c+ms.length) out) :
    WaitingSummary P b.L b.H b.C c ms (out.control (c+ms.length)) := by
  induction plan generalizing c with
  | waiting close => exact .waiting c quota close
  | active z h critical high bounds supplied => exact .active c h quota bounds
  | loss z f fs out critical domain losing tail ih =>
    have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
    have ht : endQuota P (c+1+fs.length) out := by rw [eq]; exact quota
    have eligible : f-P.d<P.E ∧ c+1<P.K :=
      ⟨by omega,post_initial_quota P b S tail (c+1) ht⟩
    have htail := ih (c+1) ht
    rw [eq] at htail
    exact .loss c f fs _ (by omega) domain eligible htail
  | disable z f critical domain =>
    have hd := disabling_end_quota P c f quota
    have no : ¬ (f-P.d<P.E ∧ c+1<P.K) := by
      intro elig
      simp [afterExit,elig] at hd
    exact .disable c f hd.1 domain no

theorem cover_prepend (P : Params) (H f : Int) (fs : List Int) (out : Control)
    (cover : HighCovered P H fs out) : HighCovered P H (f::fs) out := by
  rcases cover with low | ⟨g,hg,hge⟩ | active | disabled
  · exact Or.inl low
  · exact Or.inr (Or.inl ⟨g,List.mem_cons_of_mem f hg,hge⟩)
  · exact Or.inr (Or.inr (Or.inl active))
  · exact Or.inr (Or.inr (Or.inr disabled))

theorem post_plan_high (P : Params) (b : Candle) (S : List Int)
    {z : Bool} {ms : List Int} {out : Finish} (plan : PostPlan P b S z ms out)
    (c : Nat) :
    z=true ∨ HighCovered P b.H ms (out.control (c+ms.length)) := by
  induction plan generalizing c with
  | waiting close => exact Or.inl rfl
  | active z h critical high bounds supplied =>
    rcases supplied with supplied | supplied
    · exact Or.inl supplied
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c+1,h,rfl,by omega⟩)))
  | loss z f fs out critical domain losing tail ih =>
    have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
    have htail := ih (c+1)
    rw [eq] at htail
    rcases htail with supplied | cover
    · have split : z=true ∨ f=b.H := by simpa using supplied
      rcases split with split | split
      · exact Or.inl split
      · exact Or.inr (Or.inr (Or.inl ⟨f,List.mem_cons_self,by omega⟩))
    · exact Or.inr (cover_prepend P b.H f fs _ cover)
  | disable z f critical domain =>
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨c+1,rfl⟩)))

theorem candle_plan_high (P : Params) (b : Candle) (S : List Int)
    (l : Live) {ms : List Int} {out : Finish} (plan : CandlePlan P b S l ms out)
    (c : Nat) : HighCovered P b.H ms (out.control (c+ms.length)) := by
  cases plan with
  | noStop guard =>
    cases l with
    | waiting =>
      by_cases he : b.H<P.E
      · exact Or.inl he
      · simp only [noStopTarget,if_neg he,Finish.control,Live.control]
        exact Or.inr (Or.inr (Or.inl ⟨c+1,b.H,rfl,Int.le_refl _⟩))
    | active h =>
      exact Or.inr (Or.inr (Or.inl ⟨c+1,max h b.H,rfl,by omega⟩))
  | loss f fs out critical domain losing tail =>
    have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
    have ht := post_plan_high P b S tail (c+1)
    rw [eq] at ht
    rcases ht with supplied | cover
    · have hf : b.H≤f := by cases l <;> simp [firstHigh] at supplied <;> omega
      exact Or.inr (Or.inl ⟨f,List.mem_cons_self,hf⟩)
    · exact cover_prepend P b.H f fs _ cover
  | disable f critical domain =>
    exact Or.inr (Or.inr (Or.inr ⟨c+1,rfl⟩))

/-- Physical OHLC witness for a local graph plan, including exact ordered stops. -/
theorem candle_plan_execution (P : Params) (b : Candle) (S : List Int)
    (l : Live) {ms : List Int} {out : Finish} (plan : CandlePlan P b S l ms out)
    (c : Nat) (incoming : l.valid P b.O) (quota : endQuota P (c+ms.length) out) :
    ∃ path : CandlePath b,
      Effect P (l.control c) path.ticks (out.control (c+ms.length)) ms := by
  have cover := candle_plan_high P b S l plan c
  cases plan with
  | noStop guard =>
    cases l with
    | waiting =>
      apply waiting_candle_construction P b _ incoming cover
      by_cases he : b.H<P.E
      · simp only [noStopTarget,if_pos he,Finish.control,Live.control]
        exact .waiting c quota (by have := b.close_bounds.2; omega)
      · simp only [noStopTarget,if_neg he,Finish.control,Live.control]
        have hd := P.distance_pos
        have hc := b.close_bounds
        have hg : P.E≤b.H ∧ b.H-P.d<b.C := by
          change b.H<P.E ∨ (P.E≤b.H ∧ b.H-P.d<b.C) at guard
          omega
        exact .active c b.H quota (by omega)
    | active h =>
      exact active_candle_construction P b (c+1) h (.survive guard)
        (by change max P.E b.O≤h ∧ h≤b.O+P.d-1 at incoming; omega) cover
  | loss f fs out critical domain losing tail =>
    have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
    have ht : endQuota P (c+1+fs.length) out := by rw [eq]; exact quota
    have hj := post_initial_quota P b S tail (c+1) ht
    have summary := post_plan_summary P b S tail (c+1) ht
    rw [eq] at summary
    cases l with
    | waiting =>
      exact waiting_candle_construction P b
        (.loss c f fs _ (by omega) domain ⟨by omega,hj⟩ summary) incoming cover
    | active h =>
      exact active_candle_construction P b (c+1) h
        (.loss f fs _ domain ⟨by omega,hj⟩ summary)
        (by change max P.E b.O≤h ∧ h≤b.O+P.d-1 at incoming; omega) cover
  | disable f critical domain =>
    have hd := disabling_end_quota P c f quota
    have no : ¬ (f-P.d<P.E ∧ c+1<P.K) := by
      intro elig; simp [afterExit,elig] at hd
    cases l with
    | waiting =>
      exact waiting_candle_construction P b (.disable c f hd.1 domain no) incoming cover
    | active h =>
      exact active_candle_construction P b (c+1) h (.disable f domain no)
        (by change max P.E b.O≤h ∧ h≤b.O+P.d-1 at incoming; omega) cover

theorem candle_plan_profit (P : Params) (b : Candle) (S : List Int)
    (l : Live) {ms : List Int} {out : Finish} (plan : CandlePlan P b S l ms out)
    (c : Nat) (incoming : l.valid P b.O) (quota : endQuota P (c+ms.length) out)
    (R : Int) :
    ∃ path : CandlePath b,
      (runTicks P ⟨l.control c,R⟩ path.ticks).control=out.control (c+ms.length) ∧
      exitPeaks P ⟨l.control c,R⟩ path.ticks=ms ∧
      (runTicks P ⟨l.control c,R⟩ path.ticks).cash=R+gains P ms := by
  obtain ⟨path,eff⟩ := candle_plan_execution P b S l plan c incoming quota
  refine ⟨path,(eff R).1,(eff R).2,?_⟩
  rw [run_cash_formula,(eff R).2]

end Weighted
end Ohlc
