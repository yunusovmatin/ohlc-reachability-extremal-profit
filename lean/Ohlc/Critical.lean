import Std

set_option autoImplicit false

namespace Ohlc

/-- Duplicate entries enumerate exactly the finite set; multiplicity is ignored. -/
def rawCritical (prices : List Int) (E d : Int) : List Int :=
  [E, E + d - 1, E + d] ++
    prices.flatMap (fun p => [p - 1, p, p + 1, p + d - 1, p + d, p + d + 1])

def critical (prices : List Int) (E d G : Int) : List Int :=
  (rawCritical prices E d).filter (fun x => decide (E ≤ x ∧ x ≤ G))

theorem mem_critical (prices : List Int) (E d G x : Int) :
    x ∈ critical prices E d G ↔ x ∈ rawCritical prices E d ∧ E ≤ x ∧ x ≤ G := by
  simp [critical]

theorem E_mem_raw (prices : List Int) (E d : Int) :
    E ∈ rawCritical prices E d := by simp [rawCritical]

theorem loss_threshold_mem_raw (prices : List Int) (E d : Int) :
    E + d - 1 ∈ rawCritical prices E d := by simp [rawCritical]

theorem nonloss_threshold_mem_raw (prices : List Int) (E d : Int) :
    E + d ∈ rawCritical prices E d := by simp [rawCritical]

theorem price_constants_mem_raw {prices : List Int} {p E d : Int} (hp : p ∈ prices) :
    p - 1 ∈ rawCritical prices E d ∧ p ∈ rawCritical prices E d ∧
    p + 1 ∈ rawCritical prices E d ∧ p + d - 1 ∈ rawCritical prices E d ∧
    p + d ∈ rawCritical prices E d ∧ p + d + 1 ∈ rawCritical prices E d := by
  have hh : ∀ x ∈ [p - 1, p, p + 1, p + d - 1, p + d, p + d + 1],
      x ∈ rawCritical prices E d := by
    intro x hx
    apply List.mem_append_right
    exact List.mem_flatMap.mpr ⟨p, hp, hx⟩
  exact ⟨hh _ (by simp), hh _ (by simp), hh _ (by simp),
    hh _ (by simp), hh _ (by simp), hh _ (by simp)⟩

theorem E_mem_critical (prices : List Int) (E d G : Int) (hEG : E ≤ G) :
    E ∈ critical prices E d G := by
  exact (mem_critical ..).mpr ⟨E_mem_raw .., by omega, hEG⟩

theorem G_mem_critical {prices : List Int} {E d G : Int}
    (hG : G ∈ prices) (hEG : E ≤ G) : G ∈ critical prices E d G := by
  exact (mem_critical ..).mpr ⟨(price_constants_mem_raw hG).2.1, hEG, by omega⟩

theorem critical_clipped {prices : List Int} {E d G x : Int}
    (hx : x ∈ critical prices E d G) : E ≤ x ∧ x ≤ G :=
  (mem_critical ..).mp hx |>.2

theorem critical_empty_below_entry (prices : List Int) (E d G : Int) (h : G < E) :
    critical prices E d G = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  have hh := critical_clipped hx
  omega

theorem raw_length (prices : List Int) (E d : Int) :
    (rawCritical prices E d).length = 3 + 6 * prices.length := by
  have hlen : (prices.flatMap (fun p => [p - 1, p, p + 1, p + d - 1,
      p + d, p + d + 1])).length = 6 * prices.length := by
    induction prices with
    | nil => simp
    | cons p ps ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil] at *
      omega
  simp only [rawCritical, List.length_append, List.length_cons, List.length_nil]
  rw [hlen]

theorem critical_length_bound (prices : List Int) (E d G : Int) :
    (critical prices E d G).length ≤ 3 + 6 * prices.length := by
  calc
    _ ≤ (rawCritical prices E d).length := List.length_filter_le _ _
    _ = _ := raw_length ..

def lower (E x : Int) : List Int → Int
  | [] => E
  | a :: xs => if a ≤ x then max a (lower E x xs) else lower E x xs

def upper (G x : Int) : List Int → Int
  | [] => G
  | a :: xs => if x ≤ a then min a (upper G x xs) else upper G x xs

theorem lower_le (E x : Int) (xs : List Int) (h : E ≤ x) :
    lower E x xs ≤ x := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    simp only [lower]
    split <;> omega

theorem lower_base (E x : Int) (xs : List Int) : E ≤ lower E x xs := by
  induction xs with
  | nil => simp [lower]
  | cons a xs ih =>
    simp only [lower]
    split <;> omega

theorem lower_dominates (E x : Int) {xs : List Int} {a : Int}
    (ha : a ∈ xs) (hx : a ≤ x) : a ≤ lower E x xs := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [lower, if_pos hx]
      omega
    · have hh := ih ha
      simp only [lower]
      split <;> omega

theorem lower_member_or_base (E x : Int) (xs : List Int) :
    lower E x xs ∈ xs ∨ lower E x xs = E := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons a xs ih =>
    simp only [lower]
    split
    · rcases (show max a (lower E x xs) = a ∨
          max a (lower E x xs) = lower E x xs by omega) with heq | heq
      · exact Or.inl (by rw [heq]; exact List.mem_cons_self)
      · rw [heq]
        rcases ih with ih | ih
        · exact Or.inl (List.mem_cons_of_mem a ih)
        · exact Or.inr ih
    · rcases ih with ih | ih
      · exact Or.inl (List.mem_cons_of_mem a ih)
      · exact Or.inr ih

theorem lower_mono (E : Int) (xs : List Int) {x y : Int} (hxy : x ≤ y) :
    lower E x xs ≤ lower E y xs := by
  induction xs with
  | nil => simp [lower]
  | cons a xs ih =>
    simp only [lower]
    split <;> split <;> omega

theorem upper_ge (G x : Int) (xs : List Int) (h : x ≤ G) :
    x ≤ upper G x xs := by
  induction xs with
  | nil => exact h
  | cons a xs ih =>
    simp only [upper]
    split <;> omega

theorem upper_base (G x : Int) (xs : List Int) : upper G x xs ≤ G := by
  induction xs with
  | nil => simp [upper]
  | cons a xs ih =>
    simp only [upper]
    split <;> omega

theorem upper_dominated (G x : Int) {xs : List Int} {a : Int}
    (ha : a ∈ xs) (hx : x ≤ a) : upper G x xs ≤ a := by
  induction xs with
  | nil => simp at ha
  | cons b xs ih =>
    rcases List.mem_cons.mp ha with rfl | ha
    · simp only [upper, if_pos hx]
      omega
    · have hh := ih ha
      simp only [upper]
      split <;> omega

theorem upper_member_or_base (G x : Int) (xs : List Int) :
    upper G x xs ∈ xs ∨ upper G x xs = G := by
  induction xs with
  | nil => exact Or.inr rfl
  | cons a xs ih =>
    simp only [upper]
    split
    · rcases (show min a (upper G x xs) = a ∨
          min a (upper G x xs) = upper G x xs by omega) with heq | heq
      · exact Or.inl (by rw [heq]; exact List.mem_cons_self)
      · rw [heq]
        rcases ih with ih | ih
        · exact Or.inl (List.mem_cons_of_mem a ih)
        · exact Or.inr ih
    · rcases ih with ih | ih
      · exact Or.inl (List.mem_cons_of_mem a ih)
      · exact Or.inr ih

theorem upper_mono (G : Int) (xs : List Int) {x y : Int} (hxy : x ≤ y) :
    upper G x xs ≤ upper G y xs := by
  induction xs with
  | nil => simp [upper]
  | cons a xs ih =>
    simp only [upper]
    split <;> split <;> omega

/-- All fields below are proved for the concrete maps; this is not an axiom. -/
structure RoundSpec (S : List Int) (E G : Int) (r : Int → Int) : Prop where
  bounds : ∀ x, E ≤ x → x ≤ G → E ≤ r x ∧ r x ≤ G
  monotone : ∀ x y, x ≤ y → r x ≤ r y
  fixed : ∀ x ∈ S, r x = x
  member : ∀ x, E ≤ x → x ≤ G → r x ∈ S

theorem lower_spec (S : List Int) (E G : Int)
    (hE : E ∈ S) (hS : ∀ x ∈ S, E ≤ x ∧ x ≤ G) :
    RoundSpec S E G (fun x => lower E x S) := by
  constructor
  · intro x hx hxG
    refine ⟨lower_base .., ?_⟩
    have h := lower_le E x S hx
    omega
  · intro x y hxy; exact lower_mono E S hxy
  · intro x hx
    have h1 := lower_le E x S (hS x hx).1
    have h2 := lower_dominates E x hx (by omega)
    omega
  · intro x hx hxG
    rcases lower_member_or_base E x S with h | h
    · exact h
    · simpa [h] using hE

theorem upper_spec (S : List Int) (E G : Int)
    (hG : G ∈ S) (hS : ∀ x ∈ S, E ≤ x ∧ x ≤ G) :
    RoundSpec S E G (fun x => upper G x S) := by
  constructor
  · intro x hx hxG
    refine ⟨?_, upper_base ..⟩
    have h := upper_ge G x S hxG
    omega
  · intro x y hxy; exact upper_mono G S hxy
  · intro x hx
    have h1 := upper_ge G x S (hS x hx).2
    have h2 := upper_dominated G x hx (by omega)
    omega
  · intro x hx hxG
    rcases upper_member_or_base G x S with h | h
    · exact h
    · simpa [h] using hG

theorem actual_lower_spec {prices : List Int} {E d G : Int}
    (hEG : E ≤ G) :
    RoundSpec (critical prices E d G) E G
      (fun x => lower E x (critical prices E d G)) := by
  exact lower_spec _ E G (E_mem_critical prices E d G hEG) (fun _ hx => critical_clipped hx)

theorem actual_upper_spec {prices : List Int} {E d G : Int}
    (hEG : E ≤ G) (hG : G ∈ prices) :
    RoundSpec (critical prices E d G) E G
      (fun x => upper G x (critical prices E d G)) := by
  exact upper_spec _ E G (G_mem_critical hG hEG) (fun _ hx => critical_clipped hx)

theorem lower_is_greatest {S : List Int} {E x : Int} (hE : E ∈ S) (hx : E ≤ x) :
    lower E x S ∈ S ∧ lower E x S ≤ x ∧
      ∀ y ∈ S, y ≤ x → y ≤ lower E x S := by
  refine ⟨?_, lower_le E x S hx, ?_⟩
  · rcases lower_member_or_base E x S with hh | hh
    · exact hh
    · simpa [hh] using hE
  · intro y hy hyx; exact lower_dominates E x hy hyx

theorem upper_is_least {S : List Int} {G x : Int} (hG : G ∈ S) (hx : x ≤ G) :
    upper G x S ∈ S ∧ x ≤ upper G x S ∧
      ∀ y ∈ S, x ≤ y → upper G x S ≤ y := by
  refine ⟨?_, upper_ge G x S hx, ?_⟩
  · rcases upper_member_or_base G x S with hh | hh
    · exact hh
    · simpa [hh] using hG
  · intro y hy hxy; exact upper_dominated G x hy hxy

end Ohlc
