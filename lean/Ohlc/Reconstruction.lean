import Ohlc.ActiveConstruction
import Ohlc.Obligations

set_option autoImplicit false

namespace Ohlc

theorem waiting_summary_round (P : Params) {prices : List Int} {G : Int}
    {r : Int → Int} (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    (L H C : Int) (hL : L ∈ prices) (hH : H ∈ prices) (hC : C ∈ prices)
    (hHG : H ≤ G) {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P L H C j ms out) :
    WaitingSummary P L H C j (ms.map r) (roundControl r out) := by
  induction summary with
  | waiting j quota close => exact .waiting j quota close
  | active j h quota bounds =>
    have hrange : P.E ≤ h ∧ h ≤ G := by omega
    have hg := final_active_guards_preserved R hrange hH hC
      (show P.E ≤ H ∧ max P.E C ≤ h ∧ h ≤ min H (C+P.d-1) by omega)
    exact .active j (r h) quota hg.2
  | loss j f fs out quota domain eligible tail ih =>
    have hrange : P.E ≤ f ∧ f ≤ G := by omega
    have dom := new_stop_domain_preserved R hrange hH hL domain
    have signs := loss_classification_preserved R hrange
    exact .loss j (r f) (fs.map r) (roundControl r out) quota dom (by omega) ih
  | disable j f quota domain disabled =>
    have hrange : P.E ≤ f ∧ f ≤ G := by omega
    have dom := new_stop_domain_preserved R hrange hH hL domain
    have signs := loss_classification_preserved R hrange
    exact .disable j (r f) quota dom (by omega)

theorem active_summary_round (P : Params) {prices : List Int} {G : Int}
    {r : Int → Int} (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    (O L H C : Int) (hL : L ∈ prices) (hH : H ∈ prices) (hC : C ∈ prices)
    (hHG : H ≤ G) {j : Nat} {h : Int} {ms : List Int} {out : Control}
    (hrange : P.E ≤ h ∧ h ≤ G)
    (summary : ActiveSummary P O L H C j h ms out) :
    ActiveSummary P O L H C j (r h) (ms.map r) (roundControl r out) := by
  cases summary with
  | survive safe =>
    simp only [List.map_nil,roundControl]
    rw [max_high_commutes R hrange hH hHG]
    exact .survive (no_stop_guards_preserved R hrange hH hL hC hHG safe)
  | loss f fs out domain eligible tail =>
    have frange : P.E ≤ f ∧ f ≤ G := by
      rcases domain.2.2 with heq | hle <;> omega
    have dom := first_stop_disjunction_preserved R hrange frange hH hL domain
    have signs := loss_classification_preserved R frange
    exact .loss (r f) (fs.map r) (roundControl r out) dom (by omega)
      (waiting_summary_round P R L H C hL hH hC hHG tail)
  | disable f domain disabled =>
    have frange : P.E ≤ f ∧ f ≤ G := by
      rcases domain.2.2 with heq | hle <;> omega
    have dom := first_stop_disjunction_preserved R hrange frange hH hL domain
    have signs := loss_classification_preserved R frange
    exact .disable (r f) dom (by omega)

theorem high_covered_round (P : Params) {prices : List Int} {G : Int}
    {r : Int → Int} (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    (H : Int) (hH : H ∈ prices) (ms : List Int) (out : Control)
    (ranges : ∀ f ∈ ms, P.E ≤ f ∧ f ≤ G)
    (active_range : ∀ j h, out = .active j h → P.E ≤ h ∧ h ≤ G)
    (cover : HighCovered P H ms out) :
    HighCovered P H (ms.map r) (roundControl r out) := by
  rcases cover with he | ⟨f,hf,hge⟩ | ⟨j,h,hout,hge⟩ | ⟨j,hout⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl ⟨r f,List.mem_map.mpr ⟨f,hf,rfl⟩,
      first_high_supplier_preserved R (ranges f hf) hH hge⟩)
  · have hh := active_range j h hout
    exact Or.inr (Or.inr (Or.inl ⟨j,r h,by rw [hout]; rfl,
      first_high_supplier_preserved R hh hH hge⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨j,by rw [hout]; rfl⟩))

/-- Exact actual-path reconstruction, with the original quantified input domain. -/
theorem critical_reconstruction (P : Params) (prices : List Int) (G : Int)
    (r : Int → Int) (R : RoundSpec (critical prices P.E P.d G) P.E G r) :
    LocalCriticalReconstruction P prices G r := by
  intro b hO hH hL hC hHG s s' valid bound ctl path
  have ub : ∀ y ∈ path.ticks, y ≤ G := by
    intro y hy
    have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
    omega
  have ranges := exit_peak_bounds P valid bound path.units ub
  have finalvalid := candle_valid P b valid ⟨path,rfl⟩
  have finalbound := run_peak_bound P bound ub
  have finalrange : ∀ j h,
      (runTicks P s path.ticks).control = .active j h → P.E ≤ h ∧ h ≤ G := by
    intro j h he
    rw [state_of_control he] at finalvalid finalbound
    exact ⟨finalvalid.2.2.1,finalbound⟩
  have cover : HighCovered P b.H (exitPeaks P s path.ticks)
      (runTicks P s path.ticks).control := candle_high_covered P b s valid path
  have rcover := high_covered_round P R b.H hH _ _ ranges finalrange cover
  obtain ⟨c,cash⟩ := s
  obtain ⟨c',cash'⟩ := s'
  cases c with
  | waiting j =>
    change c' = .waiting j at ctl
    subst c'
    have summary := waiting_summary_extraction P b.L b.H b.C b.O j cash path.ticks
      valid path.units path.bounds path.closes
    have rounded := waiting_summary_round P R b.L b.H b.C hL hH hC hHG summary
    obtain ⟨path',eff⟩ := waiting_candle_construction P b rounded valid.2 rcover
    exact ⟨path',eff cash'⟩
  | active j h =>
    change c' = .active j (r h) at ctl
    subst c'
    have hrange : P.E ≤ h ∧ h ≤ G := ⟨valid.2.2.1,bound⟩
    have incoming : max P.E b.O ≤ h ∧ h-P.d < b.O := by
      have hp := valid.2.2.2.1
      have he := valid.2.2.1
      have hs := valid.2.2.2.2
      omega
    have summary := active_summary_extraction P b j h cash path valid
    have rounded := active_summary_round P R b.O b.L b.H b.C hL hH hC hHG hrange summary
    obtain ⟨path',eff⟩ := active_candle_construction P b j (r h) rounded
      (incoming_validity_preserved R hrange hO incoming) rcover
    exact ⟨path',eff cash'⟩
  | disabled j =>
    change c' = .disabled j at ctl
    subst c'
    refine ⟨canonicalCandlePath b,?_,?_⟩
    · simp only [disabled_run_absorbs,roundControl]
    · simp only [disabled_exits_empty,List.map_nil]

theorem floor_reconstruction (P : Params) (prices : List Int) (G : Int) :
    FloorReconstructionTarget P prices G := by
  intro he _hg
  exact critical_reconstruction P prices G _ (actual_lower_spec he)

theorem ceiling_reconstruction (P : Params) (prices : List Int) (G : Int) :
    CeilingReconstructionTarget P prices G := by
  intro he hg
  exact critical_reconstruction P prices G _ (actual_upper_spec he hg)

end Ohlc
