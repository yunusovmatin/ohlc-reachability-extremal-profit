import Ohlc.Critical
import Ohlc.Semantics

set_option autoImplicit false

namespace Ohlc

variable {prices : List Int} {E d G : Int} {r : Int → Int}

theorem keep_upper (R : RoundSpec (critical prices E d G) E G r)
    {x c : Int} (hx : E ≤ x ∧ x ≤ G) (hc : c ∈ rawCritical prices E d)
    (hxc : x ≤ c) : r x ≤ c := by
  by_cases hE : E ≤ c
  · by_cases hG : c ≤ G
    · have cm : c ∈ critical prices E d G := (mem_critical ..).mpr ⟨hc,hE,hG⟩
      have h := R.monotone x c hxc
      rw [R.fixed c cm] at h
      exact h
    · have h := (R.bounds x hx.1 hx.2).2
      omega
  · omega

theorem keep_lower (R : RoundSpec (critical prices E d G) E G r)
    {x c : Int} (hx : E ≤ x ∧ x ≤ G) (hc : c ∈ rawCritical prices E d)
    (hcx : c ≤ x) : c ≤ r x := by
  by_cases hE : E ≤ c
  · by_cases hG : c ≤ G
    · have cm : c ∈ critical prices E d G := (mem_critical ..).mpr ⟨hc,hE,hG⟩
      have h := R.monotone c x hcx
      rw [R.fixed c cm] at h
      exact h
    · omega
  · have h := (R.bounds x hx.1 hx.2).1
    omega

theorem keep_strict_upper (R : RoundSpec (critical prices E d G) E G r)
    {x c : Int} (hx : E ≤ x ∧ x ≤ G) (hc : c - 1 ∈ rawCritical prices E d)
    (hxc : x < c) : r x < c := by
  have h := keep_upper R hx hc (show x ≤ c - 1 by omega)
  omega

theorem keep_strict_lower (R : RoundSpec (critical prices E d G) E G r)
    {x c : Int} (hx : E ≤ x ∧ x ≤ G) (hc : c + 1 ∈ rawCritical prices E d)
    (hcx : c < x) : c < r x := by
  have h := keep_lower R hx hc (show c + 1 ≤ x by omega)
  omega

theorem high_plus_one_retained {H h : Int} (hH : H ∈ prices)
    (he : E ≤ H) (above : H < h) (bound : h ≤ G) :
    H + 1 ∈ critical prices E d G := by
  exact (mem_critical ..).mpr
    ⟨(price_constants_mem_raw hH).2.2.1, by omega, by omega⟩

theorem inherited_stays_above_high
    (R : RoundSpec (critical prices E d G) E G r)
    {H h : Int} (hH : H ∈ prices) (hh : E ≤ h ∧ h ≤ G) (above : H < h) :
    H < r h := by
  exact keep_strict_lower R hh (price_constants_mem_raw hH).2.2.1 above

theorem below_entry_high_stays_below_peak
    (R : RoundSpec (critical prices E d G) E G r)
    {H h : Int} (hh : E ≤ h ∧ h ≤ G) (hH : H < E) : H < r h := by
  have h := (R.bounds h hh.1 hh.2).1
  omega

theorem loss_classification_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {M : Int} (hm : E ≤ M ∧ M ≤ G) :
    r M < E + d ↔ M < E + d := by
  constructor
  · intro h
    by_cases hm' : M < E + d
    · exact hm'
    · have hh := keep_lower R hm (nonloss_threshold_mem_raw prices E d)
          (show E + d ≤ M by omega)
      omega
  · intro h
    exact keep_strict_upper R hm (loss_threshold_mem_raw prices E d) h

theorem nonloss_classification_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {M : Int} (hm : E ≤ M ∧ M ≤ G) :
    E + d ≤ r M ↔ E + d ≤ M := by
  have h := loss_classification_preserved R hm
  omega

theorem first_stop_disjunction_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {h f H L : Int} (_hh : E ≤ h ∧ h ≤ G) (hf : E ≤ f ∧ f ≤ G)
    (hH : H ∈ prices) (hL : L ∈ prices)
    (dom : h ≤ f ∧ L + d ≤ f ∧ (f = h ∨ f ≤ H)) :
    r h ≤ r f ∧ L + d ≤ r f ∧ (r f = r h ∨ r f ≤ H) := by
  refine ⟨R.monotone h f dom.1,
    keep_lower R hf (price_constants_mem_raw hL).2.2.2.2.1 dom.2.1, ?_⟩
  rcases dom.2.2 with heq | hle
  · exact Or.inl (congrArg r heq)
  · exact Or.inr (keep_upper R hf (price_constants_mem_raw hH).2.1 hle)

theorem new_stop_domain_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {M H L : Int} (hm : E ≤ M ∧ M ≤ G) (hH : H ∈ prices) (hL : L ∈ prices)
    (dom : max E (L + d) ≤ M ∧ M ≤ H) :
    max E (L + d) ≤ r M ∧ r M ≤ H := by
  have lo := keep_lower R hm (price_constants_mem_raw hL).2.2.2.2.1
    (show L + d ≤ M by omega)
  have base := (R.bounds M hm.1 hm.2).1
  exact ⟨by omega, keep_upper R hm (price_constants_mem_raw hH).2.1 dom.2⟩

theorem incoming_validity_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {h O : Int} (hh : E ≤ h ∧ h ≤ G) (hO : O ∈ prices)
    (valid : max E O ≤ h ∧ h - d < O) :
    max E O ≤ r h ∧ r h - d < O := by
  have lo := keep_lower R hh (price_constants_mem_raw hO).2.1 (show O ≤ h by omega)
  have base := (R.bounds h hh.1 hh.2).1
  have hi := keep_upper R hh (price_constants_mem_raw hO).2.2.2.1
    (show h ≤ O + d - 1 by omega)
  omega

theorem max_high_commutes (R : RoundSpec (critical prices E d G) E G r)
    {h H : Int} (hh : E ≤ h ∧ h ≤ G) (hH : H ∈ prices) (hHG : H ≤ G) :
    r (max h H) = max (r h) H := by
  by_cases he : E ≤ H
  · have hf : r H = H :=
      R.fixed H ((mem_critical ..).mpr ⟨(price_constants_mem_raw hH).2.1,he,hHG⟩)
    by_cases hle : h ≤ H
    · have hmono := R.monotone h H hle
      rw [hf] at hmono
      rw [show max h H = H by omega, hf]
      omega
    · have hmono := R.monotone H h (show H ≤ h by omega)
      rw [hf] at hmono
      rw [show max h H = h by omega]
      omega
  · have hbase := (R.bounds h hh.1 hh.2).1
    rw [show max h H = h by omega]
    omega

theorem no_stop_guards_preserved (R : RoundSpec (critical prices E d G) E G r)
    {h H L C : Int} (hh : E ≤ h ∧ h ≤ G)
    (hH : H ∈ prices) (hL : L ∈ prices) (hC : C ∈ prices) (hHG : H ≤ G)
    (guards : L > h - d ∧ C > max h H - d) :
    L > r h - d ∧ C > max (r h) H - d := by
  have hlo := keep_upper R hh (price_constants_mem_raw hL).2.2.2.1
    (show h ≤ L + d - 1 by omega)
  have hrange : E ≤ max h H ∧ max h H ≤ G := by omega
  have hhi := keep_upper R hrange (price_constants_mem_raw hC).2.2.2.1
    (show max h H ≤ C + d - 1 by omega)
  rw [max_high_commutes R hh hH hHG] at hhi
  omega

theorem first_high_supplier_preserved (R : RoundSpec (critical prices E d G) E G r)
    {f H : Int} (hf : E ≤ f ∧ f ≤ G) (hH : H ∈ prices) (high : H ≤ f) :
    H ≤ r f := keep_lower R hf (price_constants_mem_raw hH).2.1 high

theorem new_high_supplier_preserved (R : RoundSpec (critical prices E d G) E G r)
    {M H : Int} (hm : E ≤ M ∧ M ≤ G) (hH : H ∈ prices) (high : M = H) :
    r M = H := by
  subst M
  exact R.fixed H ((mem_critical ..).mpr ⟨(price_constants_mem_raw hH).2.1,hm⟩)

theorem final_active_guards_preserved
    (R : RoundSpec (critical prices E d G) E G r)
    {h H C : Int} (hh : E ≤ h ∧ h ≤ G) (hH : H ∈ prices) (hC : C ∈ prices)
    (guards : E ≤ H ∧ max E C ≤ h ∧ h ≤ min H (C + d - 1)) :
    E ≤ H ∧ max E C ≤ r h ∧ r h ≤ min H (C + d - 1) := by
  have lo := keep_lower R hh (price_constants_mem_raw hC).2.1 (show C ≤ h by omega)
  have base := (R.bounds h hh.1 hh.2).1
  have hi := keep_upper R hh (price_constants_mem_raw hH).2.1 (show h ≤ H by omega)
  have hc := keep_upper R hh (price_constants_mem_raw hC).2.2.2.1
    (show h ≤ C + d - 1 by omega)
  omega

theorem marked_cash_monotone (P : Params) (C : Int) (s t : State)
    (same_inventory : s.control.isActive = t.control.isActive)
    (cash_le : s.cash ≤ t.cash) : marked P C s ≤ marked P C t := by
  simp only [marked, same_inventory]
  omega

end Ohlc
