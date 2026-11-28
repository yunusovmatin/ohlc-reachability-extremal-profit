import Ohlc.LegExecution

set_option autoImplicit false

namespace Ohlc

theorem no_exits_cons (P : Params) (s : State) (y : Int) (ys : List Int)
    (h : exitPeaks P s (y :: ys) = []) :
    stopPeak P s y = none ∧ exitPeaks P (tick P s y) ys = [] := by
  cases hp : stopPeak P s y with
  | none => exact ⟨rfl, by simpa [exitPeaks, hp] using h⟩
  | some f => simp [exitPeaks, hp] at h

theorem first_exit_split (P : Params) (s : State) (xs : List Int)
    (f : Int) (fs : List Int) (hf : exitPeaks P s xs = f :: fs) :
    ∃ pre y post, xs = pre ++ y :: post ∧
      exitPeaks P s pre = [] ∧
      stopPeak P (runTicks P s pre) y = some f ∧
      exitPeaks P (tick P (runTicks P s pre) y) post = fs := by
  induction xs generalizing s with
  | nil => simp [exitPeaks] at hf
  | cons y ys ih =>
    cases hp : stopPeak P s y with
    | some h =>
      simp only [exitPeaks, hp, List.cons.injEq] at hf
      exact ⟨[],y,ys,rfl,rfl,by simpa [hf.1] using hp,hf.2⟩
    | none =>
      have ht : exitPeaks P (tick P s y) ys = f :: fs := by
        simpa only [exitPeaks, hp] using hf
      obtain ⟨pre,z,post,he,hpre,hstop,hpost⟩ := ih (tick P s y) ht
      exact ⟨y::pre,z,post,by simp [he],by simpa [exitPeaks,hp] using hpre,
        hstop,hpost⟩

theorem no_exits_active (P : Params) (p : Int) (j : Nat) (h R : Int)
    (xs : List Int) (valid : ValidAt P p ⟨.active j h,R⟩)
    (units : UnitWalkFrom p xs) (none : exitPeaks P ⟨.active j h,R⟩ xs = []) :
    ∃ f, (runTicks P ⟨.active j h,R⟩ xs).control = .active j f ∧
      h ≤ f ∧ (f = h ∨ f ∈ xs) ∧
      (∀ y ∈ p :: xs, y ≤ f) ∧
      (∀ y ∈ p :: xs, h - P.d < y) := by
  induction xs generalizing p h with
  | nil =>
    exact ⟨h,rfl,Int.le_refl _,Or.inl rfl,
      by simpa using valid.2.2.2.1,
      by simpa using valid.2.2.2.2⟩
  | cons y ys ih =>
    obtain ⟨hn,ht⟩ := no_exits_cons P _ y ys none
    have ne : y ≠ h - P.d := by
      intro he; simp [stopPeak,he] at hn
    have eq : tick P ⟨.active j h,R⟩ y = ⟨.active j (max h y),R⟩ :=
      no_stop_peak_update P j h R y ne
    have vt := tick_valid P valid units.1
    rw [eq] at vt ht
    obtain ⟨f,hf,hge,hor,hall,hsafe⟩ := ih y (max h y) vt units.2 ht
    refine ⟨f,by simpa only [runTicks,eq] using hf,by omega,?_,?_,?_⟩
    · rcases hor with hor | hor
      · by_cases he : h ≤ y
        · exact Or.inr (List.mem_cons.mpr (Or.inl (by omega)))
        · exact Or.inl (by omega)
      · exact Or.inr (List.mem_cons_of_mem y hor)
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z; have hp := valid.2.2.2.1; omega
      · exact hall z hz
    · intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · simpa [hz] using valid.2.2.2.2
      · have hsafe' := hsafe z hz
        omega

theorem no_exits_waiting (P : Params) (p : Int) (j : Nat) (R : Int)
    (xs : List Int) (valid : ValidAt P p ⟨.waiting j,R⟩)
    (units : UnitWalkFrom p xs) (none : exitPeaks P ⟨.waiting j,R⟩ xs = []) :
    ((runTicks P ⟨.waiting j,R⟩ xs).control = .waiting j ∧
      ∀ y ∈ p :: xs, y < P.E) ∨
    ∃ h, (runTicks P ⟨.waiting j,R⟩ xs).control = .active (j+1) h ∧
      P.E ≤ h ∧ h ∈ xs ∧ ∀ y ∈ p :: xs, y ≤ h := by
  induction xs generalizing p with
  | nil => exact Or.inl ⟨rfl,by simpa using valid.2⟩
  | cons y ys ih =>
    have ht : exitPeaks P (tick P ⟨.waiting j,R⟩ y) ys = [] :=
      (no_exits_cons P _ y ys none).2
    have vt := tick_valid P valid units.1
    by_cases he : y = P.E
    · have eq := mandatory_entry P j R
      rw [he,eq] at vt ht
      obtain ⟨h,hf,hge,hor,hall,_⟩ :=
        no_exits_active P P.E (j+1) P.E R ys vt (by simpa [he] using units.2) ht
      refine Or.inr ⟨h,by simpa only [runTicks,he,eq] using hf,hge,?_,?_⟩
      · rcases hor with hor | hor
        · exact List.mem_cons.mpr (Or.inl (by omega))
        · exact List.mem_cons_of_mem y hor
      · intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; have hp := valid.2; omega
        · exact hall z (by simpa [he] using hz)
    · have eq := waiting_nonentry P j R y he
      rw [eq] at vt ht
      rcases ih y vt units.2 ht with ⟨hf,hbelow⟩ | ⟨h,hf,hge,hin,hall⟩
      · refine Or.inl ⟨by simpa only [runTicks,eq] using hf,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · simpa [hz] using valid.2
        · exact hbelow z hz
      · refine Or.inr ⟨h,by simpa only [runTicks,eq] using hf,hge,
          List.mem_cons_of_mem y hin,?_⟩
        intro z hz
        rcases List.mem_cons.mp hz with hz | hz
        · subst z; have hp := valid.2; omega
        · exact hall z hz

/-- Every initial active peak is covered by an eventual stop or surviving peak. -/
theorem active_peak_eventual (P : Params) (j : Nat) (h R : Int) (xs : List Int) :
    (∃ f ∈ exitPeaks P ⟨.active j h,R⟩ xs, h ≤ f) ∨
    (∃ f, (runTicks P ⟨.active j h,R⟩ xs).control = .active j f ∧ h ≤ f) := by
  induction xs generalizing h with
  | nil => exact Or.inr ⟨h,rfl,Int.le_refl _⟩
  | cons y ys ih =>
    by_cases he : y = h - P.d
    · exact Or.inl ⟨h,by simp [exitPeaks,stopPeak,he],Int.le_refl _⟩
    · have eq := no_stop_peak_update P j h R y he
      rcases ih (max h y) with ⟨f,hf,hge⟩ | ⟨f,hf,hge⟩
      · exact Or.inl ⟨f,by simpa [exitPeaks,stopPeak,he,eq] using hf,by omega⟩
      · exact Or.inr ⟨f,by simpa only [runTicks,eq] using hf,by omega⟩

def PriceCovered (P : Params) (s : State) (xs : List Int) (p : Int) : Prop :=
  p < P.E ∨
  (∃ f ∈ exitPeaks P s xs, p ≤ f) ∨
  (∃ j f, (runTicks P s xs).control = .active j f ∧ p ≤ f) ∨
  (∃ j, (runTicks P s xs).control = .disabled j)

theorem starting_price_covered (P : Params) (p : Int) (s : State) (xs : List Int)
    (valid : ValidAt P p s) : PriceCovered P s xs p := by
  obtain ⟨ctl,R⟩ := s
  cases ctl with
  | waiting j => exact Or.inl valid.2
  | disabled j =>
    exact Or.inr (Or.inr (Or.inr ⟨j,
      congrArg State.control (disabled_run_absorbs P j R xs)⟩))
  | active j h =>
    have hp := valid.2.2.2.1
    rcases active_peak_eventual P j h R xs with ⟨f,hf,hge⟩ | ⟨f,hf,hge⟩
    · exact Or.inr (Or.inl ⟨f,hf,by omega⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j,f,hf,by omega⟩))

theorem visited_price_covered (P : Params) (p : Int) (s : State) (xs : List Int)
    (valid : ValidAt P p s) (units : UnitWalkFrom p xs) :
    ∀ z ∈ p :: xs, PriceCovered P s xs z := by
  induction xs generalizing p s with
  | nil =>
    intro z hz
    have he : z = p := by simpa using hz
    subst z; exact starting_price_covered P p s []
      valid
  | cons y ys ih =>
    intro z hz
    rcases List.mem_cons.mp hz with hz | hz
    · subst z; exact starting_price_covered P p s (y::ys) valid
    · have ht := ih y (tick P s y) (tick_valid P valid units.1) units.2 z hz
      rcases ht with ht | ⟨f,hf,hge⟩ | ⟨j,f,hf,hge⟩ | ⟨j,hf⟩
      · exact Or.inl ht
      · apply Or.inr; apply Or.inl
        refine ⟨f,?_,hge⟩
        cases hp : stopPeak P s y with
        | none => simpa [exitPeaks,hp] using hf
        | some h => simpa only [exitPeaks,hp] using List.mem_cons_of_mem h hf
      · exact Or.inr (Or.inr (Or.inl ⟨j,f,hf,hge⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j,hf⟩))

theorem candle_high_covered (P : Params) (b : Candle) (s : State)
    (valid : ValidAt P b.O s) (path : CandlePath b) :
    PriceCovered P s path.ticks b.H :=
  visited_price_covered P b.O s path.ticks valid path.units b.H path.high_hit

end Ohlc
