import Ohlc.GraphSoundness

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def criticalControl (S : List Int) : Control → Prop
  | .active _ h => h∈S
  | _ => True

def CriticalSchedule (P : Params) (S : List Int) (s : State) : List (List Int) → Prop
  | [] => criticalControl S s.control
  | xs::xss => criticalControl S s.control ∧
      (∀ f∈exitPeaks P s xs, f∈S) ∧ CriticalSchedule P S (runTicks P s xs) xss

theorem summary_disable_quota (P : Params) (j : Nat) (f : Int)
    (quota : j≤P.K) (disabled : ¬(f-P.d<P.E ∧ j<P.K)) :
    endQuota P j (.disabled (exitTerminal P f)) := by
  by_cases he : P.E+P.d≤f
  · simp only [exitTerminal,if_pos he,endQuota]; exact quota
  · simp only [exitTerminal,if_neg he,endQuota]
    omega

theorem empty_wait_high (P : Params) (H : Int) (j : Nat)
    (cover : HighCovered P H [] (.waiting j)) : H<P.E := by
  rcases cover with low | ⟨f,hf,_⟩ | ⟨k,h,he,_⟩ | ⟨k,he⟩
  · exact low
  · simp at hf
  · contradiction
  · contradiction

theorem empty_active_high (P : Params) (H h : Int) (j : Nat)
    (range : P.E≤h ∧ h≤H) (cover : HighCovered P H [] (.active j h)) : h=H := by
  rcases cover with low | ⟨f,hf,_⟩ | ⟨k,g,he,hge⟩ | ⟨k,he⟩
  · omega
  · simp at hf
  · have hg := (Control.active.inj he).2; omega
  · contradiction

theorem advance_high_cover (P : Params) (b : Candle) (z : Bool) (f : Int)
    (fs : List Int) (out : Control) (domain : newDomain P b f)
    (cover : z=true ∨ HighCovered P b.H (f::fs) out) :
    (z || decide (f=b.H))=true ∨ HighCovered P b.H fs out := by
  change max P.E (b.L+P.d)≤f ∧ f≤b.H at domain
  rcases cover with supplied | cover
  · exact Or.inl (by simp [supplied])
  · rcases cover with low | ⟨g,hg,hge⟩ | active | disabled
    · omega
    · rcases List.mem_cons.mp hg with hg | hg
      · have eq : f=b.H := by omega
        exact Or.inl (by simp [eq])
      · exact Or.inr (Or.inr (Or.inl ⟨g,hg,hge⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl active)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr disabled)))

theorem post_plan_completeness (P : Params) (b : Candle) (S : List Int)
    {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P b.L b.H b.C j ms out)
    (critical : ∀ f∈ms, f∈S) (finalCritical : criticalControl S out)
    (z : Bool) (lowFlag : b.H<P.E → z=true)
    (cover : z=true ∨ HighCovered P b.H ms out) :
    ∃ finish, PostPlan P b S z ms finish ∧
      out=finish.control (j+ms.length) ∧ endQuota P (j+ms.length) finish := by
  induction summary generalizing z with
  | waiting j quota close =>
    have hz : z=true := by
      rcases cover with hz | hc
      · exact hz
      · exact lowFlag (empty_wait_high P b.H j hc)
    subst z
    exact ⟨.live .waiting,.waiting close,rfl,quota⟩
  | active j h quota bounds =>
    have supplied : z=true ∨ h=b.H := by
      rcases cover with hz | hc
      · exact Or.inl hz
      · exact Or.inr (empty_active_high P b.H h (j+1) (by omega) hc)
    exact ⟨.live (.active h),.active z h finalCritical (by omega) bounds supplied,rfl,quota⟩
  | loss j f fs out quota domain eligible tail ih =>
    have dom : newDomain P b f := domain
    have next := advance_high_cover P b z f fs out dom cover
    have low : b.H<P.E → (z || decide (f=b.H))=true := by intro h; omega
    obtain ⟨finish,plan,hout,hquota⟩ :=
      ih (fun g hg => critical g (List.mem_cons_of_mem f hg)) finalCritical
        (z || decide (f=b.H)) low next
    have eq : j+1+fs.length=j+(f::fs).length := by simp; omega
    rw [eq] at hout hquota
    exact ⟨finish,.loss z f fs finish (critical f List.mem_cons_self) dom (by omega) plan,hout,hquota⟩
  | disable j f quota domain disabled =>
    exact ⟨.disabled (exitTerminal P f),
      .disable z f (critical f List.mem_cons_self) domain,rfl,
      summary_disable_quota P (j+1) f (by omega) disabled⟩

theorem first_tail_cover (P : Params) (b : Candle) (l : Live) (f : Int)
    (fs : List Int) (out : Control) (dom : firstDomain P b l f)
    (cover : HighCovered P b.H (f::fs) out) :
    firstHigh b l f=true ∨ HighCovered P b.H fs out := by
  by_cases he : firstHigh b l f=true
  · exact Or.inl he
  · have less : f<b.H := by
      cases l <;> simp [firstHigh,firstDomain] at he dom <;> omega
    exact Or.inr (cover_tail P b.H f fs out less cover)

theorem candle_plan_from_path (P : Params) (b : Candle) (S : List Int)
    (l : Live) (c : Nat) (R : Int) (path : CandlePath b)
    (valid : ValidAt P b.O ⟨l.control c,R⟩)
    (critical : ∀ f∈exitPeaks P ⟨l.control c,R⟩ path.ticks, f∈S)
    (finalCritical : criticalControl S (runTicks P ⟨l.control c,R⟩ path.ticks).control) :
    ∃ finish, CandlePlan P b S l (exitPeaks P ⟨l.control c,R⟩ path.ticks) finish ∧
      (runTicks P ⟨l.control c,R⟩ path.ticks).control =
        finish.control (c+(exitPeaks P ⟨l.control c,R⟩ path.ticks).length) ∧
      endQuota P (c+(exitPeaks P ⟨l.control c,R⟩ path.ticks).length) finish := by
  have cover : HighCovered P b.H (exitPeaks P ⟨l.control c,R⟩ path.ticks)
      (runTicks P ⟨l.control c,R⟩ path.ticks).control :=
    candle_high_covered P b _ valid path
  cases l with
  | waiting =>
    simp only [Live.control] at *
    have summary := waiting_summary_extraction P b.L b.H b.C b.O c R path.ticks
      valid path.units path.bounds path.closes
    generalize hx : exitPeaks P ⟨.waiting c,R⟩ path.ticks = ms at *
    generalize hy : (runTicks P ⟨.waiting c,R⟩ path.ticks).control = out at *
    cases summary with
    | waiting j quota close =>
      have hh := empty_wait_high P b.H c cover
      have guard : noStopGuard P b .waiting := Or.inl hh
      have plan := CandlePlan.noStop (S:=S) guard
      have normal : CandlePlan P b S .waiting [] (.live .waiting) := by
        simpa only [noStopTarget,if_pos hh] using plan
      exact ⟨.live .waiting,normal,rfl,quota⟩
    | active j h quota bounds =>
      have hh : h=b.H := empty_active_high P b.H h (c+1) (by omega) cover
      subst h
      have he : ¬ b.H<P.E := by omega
      have guard : noStopGuard P b .waiting := Or.inr ⟨by omega,by omega⟩
      have plan := CandlePlan.noStop (S:=S) guard
      have normal : CandlePlan P b S .waiting [] (.live (.active b.H)) := by
        simpa only [noStopTarget,if_neg he] using plan
      exact ⟨.live (.active b.H),normal,rfl,quota⟩
    | loss j f fs out quota domain eligible tail =>
      have next := first_tail_cover P b .waiting f fs out domain cover
      have low : b.H<P.E → firstHigh b .waiting f=true := by intro h; omega
      obtain ⟨finish,plan,hout,hquota⟩ :=
        post_plan_completeness P b S tail
          (fun g hg => critical g (List.mem_cons_of_mem f hg)) finalCritical
          (firstHigh b .waiting f) low next
      have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
      rw [eq] at hout hquota
      exact ⟨finish,.loss f fs finish (critical f List.mem_cons_self) domain (by omega) plan,hout,hquota⟩
    | disable j f quota domain disabled =>
      exact ⟨.disabled (exitTerminal P f),.disable f (critical f List.mem_cons_self) domain,
        rfl,summary_disable_quota P (c+1) f (by omega) disabled⟩
  | active h =>
    simp only [Live.control] at *
    have summary := active_summary_extraction P b (c+1) h R path valid
    have initialQuota : c<P.K := (live_valid_iff P b.O (.active h) c R).mp valid |>.1
    generalize hx : exitPeaks P ⟨.active (c+1) h,R⟩ path.ticks = ms at *
    generalize hy : (runTicks P ⟨.active (c+1) h,R⟩ path.ticks).control = out at *
    cases summary with
    | survive safe =>
      exact ⟨.live (.active (max h b.H)),.noStop safe,rfl,initialQuota⟩
    | loss f fs out domain eligible tail =>
      have next := first_tail_cover P b (.active h) f fs out domain cover
      have low : b.H<P.E → firstHigh b (.active h) f=true := by
        intro he
        simp only [firstHigh,decide_eq_true_eq]
        have hbase := valid.2.2.1
        omega
      obtain ⟨finish,plan,hout,hquota⟩ :=
        post_plan_completeness P b S tail
          (fun g hg => critical g (List.mem_cons_of_mem f hg)) finalCritical
          (firstHigh b (.active h) f) low next
      have eq : c+1+fs.length=c+(f::fs).length := by simp; omega
      rw [eq] at hout hquota
      exact ⟨finish,.loss f fs finish (critical f List.mem_cons_self) domain (by omega) plan,hout,hquota⟩
    | disable f domain disabled =>
      exact ⟨.disabled (exitTerminal P f),.disable f (critical f List.mem_cons_self) domain,rfl,
        summary_disable_quota P (c+1) f (by omega) disabled⟩

end Weighted
end Ohlc
