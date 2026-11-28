import Ohlc.EventExtraction

set_option autoImplicit false

namespace Ohlc

theorem stop_some_iff (P : Params) (s : State) (y f : Int) :
    stopPeak P s y = some f ↔
      ∃ j, s.control = .active j f ∧ y = f - P.d := by
  obtain ⟨ctl,R⟩ := s
  cases ctl with
  | waiting j => simp [stopPeak]
  | disabled j => simp [stopPeak]
  | active j h =>
    by_cases he : y = h - P.d
    · simp [stopPeak,he]
    · simp [stopPeak,he]
      intro hf
      subst f
      exact he

theorem tick_at_stop (P : Params) (j : Nat) (h R : Int) :
    tick P ⟨.active j h,R⟩ (h-P.d) =
      ⟨afterExit P j h,R+(h-P.d-P.E)⟩ := by simp [tick,afterExit]

/-- Necessary reset summaries with exact stop order and exact entry indices. -/
inductive WaitingSummary (P : Params) (L H C : Int) :
    Nat → List Int → Control → Prop where
  | waiting (j : Nat) (quota : j < P.K) (close : C < P.E) :
      WaitingSummary P L H C j [] (.waiting j)
  | active (j : Nat) (h : Int) (quota : j < P.K)
      (bounds : max P.E C ≤ h ∧ h ≤ min H (C+P.d-1)) :
      WaitingSummary P L H C j [] (.active (j+1) h)
  | loss (j : Nat) (f : Int) (fs : List Int) (out : Control)
      (quota : j < P.K) (domain : max P.E (L+P.d) ≤ f ∧ f ≤ H)
      (eligible : f-P.d < P.E ∧ j+1 < P.K)
      (tail : WaitingSummary P L H C (j+1) fs out) :
      WaitingSummary P L H C j (f::fs) out
  | disable (j : Nat) (f : Int)
      (quota : j < P.K) (domain : max P.E (L+P.d) ≤ f ∧ f ≤ H)
      (disabled : ¬ (f-P.d < P.E ∧ j+1 < P.K)) :
      WaitingSummary P L H C j [f] (.disabled (j+1))

theorem waiting_summary_extraction (P : Params) (L H C p : Int)
    (j : Nat) (R : Int) (xs : List Int)
    (valid : ValidAt P p ⟨.waiting j,R⟩)
    (units : UnitWalkFrom p xs)
    (bounds : ∀ z ∈ p :: xs, L ≤ z ∧ z ≤ H)
    (closes : endPrice p xs = C) :
    WaitingSummary P L H C j (exitPeaks P ⟨.waiting j,R⟩ xs)
      (runTicks P ⟨.waiting j,R⟩ xs).control := by
  have aux : ∀ n : Nat, ∀ xs : List Int, xs.length ≤ n →
      ∀ (p : Int) (j : Nat) (R : Int),
      ValidAt P p ⟨.waiting j,R⟩ →
      UnitWalkFrom p xs →
      (∀ z ∈ p :: xs, L ≤ z ∧ z ≤ H) →
      endPrice p xs = C →
      WaitingSummary P L H C j (exitPeaks P ⟨.waiting j,R⟩ xs)
        (runTicks P ⟨.waiting j,R⟩ xs).control := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs len p j R valid units bounds closes
      cases hx : exitPeaks P ⟨.waiting j,R⟩ xs with
      | nil =>
        have facts := no_exits_waiting P p j R xs valid units hx
        rcases facts with ⟨hc,hbelow⟩ | ⟨f,hc,he,hmem,hcover⟩
        · rw [hc]
          exact .waiting j valid.1 (hbelow C (by rw [← closes]; exact end_mem ..))
        · rw [hc]
          have hb := (bounds f (List.mem_cons_of_mem p hmem)).2
          have vf := run_valid P valid units
          rw [closes] at vf
          have veq := state_of_control hc
          rw [veq] at vf
          simp only [ValidAt] at vf
          exact .active j f valid.1 (by omega)
      | cons f fs =>
        obtain ⟨pre,y,post,split,hpre,hstop,hpost⟩ :=
          first_exit_split P _ xs f fs hx
        have hu := (units_append p pre (y::post)).mp
          (show UnitWalkFrom p (pre++y::post) by rw [← split]; exact units)
        have prebounds : ∀ z ∈ pre, L ≤ z ∧ z ≤ H := by
          intro z hz
          apply bounds z
          rw [split]
          exact List.mem_cons_of_mem p (List.mem_append_left _ hz)
        have ybounds : L ≤ y ∧ y ≤ H := by
          apply bounds y
          rw [split]
          exact List.mem_cons_of_mem p (List.mem_append_right pre List.mem_cons_self)
        have postbounds : ∀ z ∈ y :: post, L ≤ z ∧ z ≤ H := by
          intro z hz
          apply bounds z
          rw [split]
          exact List.mem_cons_of_mem p (List.mem_append_right pre hz)
        have postclose : endPrice y post = C := by
          simpa only [split,end_append,endPrice] using closes
        obtain ⟨k,hk,hy⟩ := (stop_some_iff P _ y f).mp hstop
        have facts := no_exits_waiting P p j R pre valid hu.1 hpre
        have kin : k = j+1 ∧ P.E ≤ f ∧ f ≤ H := by
          rcases facts with ⟨hc,_⟩ | ⟨g,hc,hge,hmem,_⟩
          · rw [hc] at hk; contradiction
          · rw [hc] at hk
            have inj := Control.active.inj hk
            have hb := prebounds g hmem
            exact ⟨inj.1.symm,by simpa [inj.2] using hge,by omega⟩
        have keq := kin.1
        subst k
        have dom : max P.E (L+P.d) ≤ f ∧ f ≤ H := by omega
        let cash := (runTicks P ⟨.waiting j,R⟩ pre).cash + (f-P.d-P.E)
        have nxt : tick P (runTicks P ⟨.waiting j,R⟩ pre) y =
            ⟨afterExit P (j+1) f,cash⟩ := by
          rw [state_of_control hk,hy,tick_at_stop]
        have final : runTicks P ⟨.waiting j,R⟩ xs =
            runTicks P ⟨afterExit P (j+1) f,cash⟩ post := by
          rw [split,run_append]
          exact congrArg (fun s => runTicks P s post) nxt
        rw [nxt] at hpost
        by_cases elig : f-P.d < P.E ∧ j+1 < P.K
        · have exitctl : afterExit P (j+1) f = .waiting (j+1) := by
            simp [afterExit,elig]
          rw [exitctl] at final hpost
          have small : post.length < n := by
            have hl := congrArg List.length split
            simp only [List.length_append,List.length_cons] at hl
            omega
          have tail := ih post.length small post (Nat.le_refl _) y (j+1) cash
            ⟨elig.2,by omega⟩ hu.2.2 postbounds postclose
          rw [hpost] at tail
          rw [final]
          exact .loss j f fs _ valid.1 dom elig tail
        · have exitctl : afterExit P (j+1) f = .disabled (j+1) := by
            simp [afterExit,elig]
          rw [exitctl,disabled_exits_empty] at hpost
          have nil : fs = [] := hpost.symm
          subst fs
          rw [final,exitctl,disabled_run_absorbs]
          exact .disable j f valid.1 dom elig
  exact aux xs.length xs (Nat.le_refl _) p j R valid units bounds closes

/-- Incoming active trade may carry a peak strictly above the candle high. -/
inductive ActiveSummary (P : Params) (O L H C : Int) (j : Nat) (h : Int) :
    List Int → Control → Prop where
  | survive (safe : h-P.d < L ∧ max h H-P.d < C) :
      ActiveSummary P O L H C j h [] (.active j (max h H))
  | loss (f : Int) (fs : List Int) (out : Control)
      (domain : h ≤ f ∧ L+P.d ≤ f ∧ (f=h ∨ f≤H))
      (eligible : f-P.d < P.E ∧ j<P.K)
      (tail : WaitingSummary P L H C j fs out) :
      ActiveSummary P O L H C j h (f::fs) out
  | disable (f : Int)
      (domain : h ≤ f ∧ L+P.d ≤ f ∧ (f=h ∨ f≤H))
      (disabled : ¬ (f-P.d < P.E ∧ j<P.K)) :
      ActiveSummary P O L H C j h [f] (.disabled j)

theorem active_summary_extraction (P : Params) (b : Candle) (j : Nat) (h R : Int)
    (path : CandlePath b) (valid : ValidAt P b.O ⟨.active j h,R⟩) :
    ActiveSummary P b.O b.L b.H b.C j h
      (exitPeaks P ⟨.active j h,R⟩ path.ticks)
      (runTicks P ⟨.active j h,R⟩ path.ticks).control := by
  cases hx : exitPeaks P ⟨.active j h,R⟩ path.ticks with
  | nil =>
    obtain ⟨f,hc,hge,hor,hcover,hsafe⟩ :=
      no_exits_active P b.O j h R path.ticks valid path.units hx
    have heq : f = max h b.H := by
      have hh := hcover b.H path.high_hit
      rcases hor with hor | hor
      · omega
      · have hb := (path.bounds f (List.mem_cons_of_mem b.O hor)).2
        omega
    rw [hc,heq]
    have hlo := hsafe b.L path.low_hit
    have vf := run_valid P valid path.units
    rw [path.closes,state_of_control hc] at vf
    change 1 ≤ j ∧ j ≤ P.K ∧ P.E ≤ f ∧ b.C ≤ f ∧ f-P.d < b.C at vf
    exact .survive (by omega)
  | cons f fs =>
    obtain ⟨pre,y,post,split,hpre,hstop,hpost⟩ :=
      first_exit_split P _ path.ticks f fs hx
    have hu := (units_append b.O pre (y::post)).mp
      (show UnitWalkFrom b.O (pre++y::post) by rw [← split]; exact path.units)
    obtain ⟨g,hc,hge,hor,_,_⟩ :=
      no_exits_active P b.O j h R pre valid hu.1 hpre
    obtain ⟨k,hk,hy⟩ := (stop_some_iff P _ y f).mp hstop
    have heq : g=f ∧ k=j := by rw [hc] at hk; have hi := Control.active.inj hk; exact ⟨hi.2,hi.1.symm⟩
    have gf := heq.1
    subst g
    have kj := heq.2
    subst k
    have ybound := path.bounds y (by
      rw [split]; exact List.mem_cons_of_mem b.O (List.mem_append_right _ List.mem_cons_self))
    have dom : h ≤ f ∧ b.L+P.d ≤ f ∧ (f=h ∨ f≤b.H) := by
      refine ⟨hge,by omega,?_⟩
      rcases hor with hor | hor
      · exact Or.inl hor
      · exact Or.inr ((path.bounds f (by
          rw [split]; exact List.mem_cons_of_mem b.O (List.mem_append_left _ hor))).2)
    let cash := (runTicks P ⟨.active j h,R⟩ pre).cash + (f-P.d-P.E)
    have nxt : tick P (runTicks P ⟨.active j h,R⟩ pre) y =
        ⟨afterExit P j f,cash⟩ := by rw [state_of_control hc,hy,tick_at_stop]
    have final : runTicks P ⟨.active j h,R⟩ path.ticks =
        runTicks P ⟨afterExit P j f,cash⟩ post := by
      rw [split,run_append]; exact congrArg (fun s => runTicks P s post) nxt
    rw [nxt] at hpost
    by_cases elig : f-P.d < P.E ∧ j<P.K
    · have exitctl : afterExit P j f = .waiting j := by simp [afterExit,elig]
      rw [exitctl] at final hpost
      have tail := waiting_summary_extraction P b.L b.H b.C y j cash post
        ⟨elig.2,by omega⟩ hu.2.2
        (by
          intro z hz
          apply path.bounds z
          rw [split]
          exact List.mem_cons_of_mem b.O (List.mem_append_right pre hz))
        (by simpa only [split,end_append,endPrice] using path.closes)
      rw [hpost] at tail
      rw [final]
      exact .loss f fs _ dom elig tail
    · have exitctl : afterExit P j f = .disabled j := by simp [afterExit,elig]
      rw [exitctl,disabled_exits_empty] at hpost
      have nil : fs=[] := hpost.symm
      subst fs
      rw [final,exitctl,disabled_run_absorbs]
      exact .disable f dom elig

end Ohlc
