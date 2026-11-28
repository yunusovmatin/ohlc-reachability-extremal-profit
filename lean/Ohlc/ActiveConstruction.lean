import Ohlc.WaitingConstruction

set_option autoImplicit false

namespace Ohlc

theorem last_waypoint_append (p : Int) (as bs : List Int) :
    lastWaypoint p (as++bs) = lastWaypoint (lastWaypoint p as) bs := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => exact ih a

def pathOfWaypoints (b : Candle) (points : List Int)
    (bounds : ∀ z ∈ points, b.L ≤ z ∧ z ≤ b.H)
    (low : b.L ∈ points) (high : b.H ∈ points)
    (close : lastWaypoint b.O points = b.C) : CandlePath b where
  ticks := waypoints b.O points
  units := waypoints_units ..
  bounds := waypoints_bounds b.O b.L b.H points b.open_bounds bounds
  low_hit := waypoint_visited b.O points b.L low
  high_hit := waypoint_visited b.O points b.H high
  closes := by rw [waypoints_end]; exact close

def firstTurn (H f : Int) : Int := if H ≤ f then H else f
def firstPoints (P : Params) (L H f : Int) : List Int := [firstTurn H f,f-P.d,L]

theorem first_turn_properties (P : Params) (b : Candle) (h f : Int)
    (valid : max P.E b.O ≤ h ∧ h-P.d < b.O)
    (dom : h≤f ∧ b.L+P.d≤f ∧ (f=h ∨ f≤b.H)) :
    b.O ≤ firstTurn b.H f ∧ firstTurn b.H f ≤ f ∧
      max h (firstTurn b.H f) = f ∧
      f-P.d < firstTurn b.H f ∧
      b.L ≤ firstTurn b.H f ∧ firstTurn b.H f ≤ b.H ∧
      b.L ≤ f-P.d ∧ f-P.d ≤ b.H := by
  have hd := P.distance_pos
  have ho := b.open_bounds
  by_cases he : b.H ≤ f <;> simp only [firstTurn,he,ite_true,ite_false]
  · simp only [true_and]
    rcases dom.2.2 with hf | hf <;> omega
  · omega

theorem first_prefix_effect (P : Params) (b : Candle) (j : Nat) (h f : Int)
    (valid : max P.E b.O ≤ h ∧ h-P.d < b.O)
    (dom : h≤f ∧ b.L+P.d≤f ∧ (f=h ∨ f≤b.H)) :
    Effect P (.active j h) (waypoints b.O (firstPoints P b.L b.H f))
      (afterExit P j f) [f] := by
  have props := first_turn_properties P b h f valid dom
  have a := leg_active_up P b.O (firstTurn b.H f) j h
    (by omega) valid.2 props.1
  rw [props.2.2.1] at a
  have c := leg_active_stop P (firstTurn b.H f) j f props.2.1 props.2.2.2.1
  have d : Effect P (afterExit P j f) (leg (f-P.d) b.L) (afterExit P j f) [] := by
    by_cases he : f-P.d < P.E ∧ j<P.K
    · simp only [afterExit,if_pos he]
      exact leg_waiting_below P _ _ j he.1 (by omega)
    · simp only [afterExit,if_neg he]
      exact leg_disabled P (f-P.d) b.L j
  simpa only [firstPoints,waypoints,List.append_nil,List.nil_append] using
    effect_append P a (effect_append P c d)

theorem first_points_bounds (P : Params) (b : Candle) (h f : Int)
    (valid : max P.E b.O ≤ h ∧ h-P.d < b.O)
    (dom : h≤f ∧ b.L+P.d≤f ∧ (f=h ∨ f≤b.H)) :
    ∀ z ∈ firstPoints P b.L b.H f, b.L≤z ∧ z≤b.H := by
  have props := first_turn_properties P b h f valid dom
  have ho := b.open_bounds
  intro z hz
  simp only [firstPoints,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl <;> omega

theorem cover_tail (P : Params) (H f : Int) (fs : List Int) (out : Control)
    (less : f < H) (cover : HighCovered P H (f::fs) out) :
    HighCovered P H fs out := by
  rcases cover with he | ⟨g,hg,hge⟩ | ha | hd
  · exact Or.inl he
  · rcases List.mem_cons.mp hg with hg | hg
    · subst g; omega
    · exact Or.inr (Or.inl ⟨g,hg,hge⟩)
  · exact Or.inr (Or.inr (Or.inl ha))
  · exact Or.inr (Or.inr (Or.inr hd))

theorem active_candle_construction (P : Params) (b : Candle)
    (j : Nat) (h : Int) {ms : List Int} {out : Control}
    (summary : ActiveSummary P b.O b.L b.H b.C j h ms out)
    (valid : max P.E b.O ≤ h ∧ h-P.d < b.O)
    (cover : HighCovered P b.H ms out) :
    ∃ path : CandlePath b, Effect P (.active j h) path.ticks out ms := by
  have ho := b.open_bounds
  have hc := b.close_bounds
  cases summary with
  | survive safe =>
    refine ⟨canonicalCandlePath b,?_⟩
    have a := leg_active_safe_down P b.O b.L j h (by omega) safe.1 ho.1
    have bb := leg_active_up P b.L b.H j h (by omega) safe.1 (by omega)
    have c := leg_active_safe_down P b.H b.C j (max h b.H) (by omega) safe.2 hc.2
    simpa [canonicalCandlePath,waypoints] using
      effect_append P a (effect_append P bb c)
  | loss f fs out dom eligible tail =>
    have lo : b.L < P.E := by omega
    let points := firstPoints P b.L b.H f ++ waitingPoints P b.L b.H b.C fs out
    have hb := first_points_bounds P b h f valid dom
    have tb := waiting_points_bounds P b.L b.H b.C tail lo hc
    have high : b.H ∈ points := by
      by_cases he : b.H ≤ f
      · apply List.mem_append_left
        simp [firstPoints,firstTurn,he]
      · exact List.mem_append_right _ (waiting_high_mem P b.L b.H b.C tail lo hc
          (cover_tail P b.H f fs out (by omega) cover))
    let path := pathOfWaypoints b points
      (by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hb z hz
        · exact tb z hz)
      (List.mem_append_left _ (by simp [firstPoints]))
      high
      (by simp only [points,last_waypoint_append,firstPoints,lastWaypoint,waiting_points_end])
    refine ⟨path,?_⟩
    have a := first_prefix_effect P b j h f valid dom
    rw [afterExit,if_pos eligible] at a
    have x := effect_append P a (waiting_points_effect P b.L b.H b.C tail lo)
    change Effect P (.active j h) (waypoints b.O points) out (f::fs)
    unfold points
    rw [waypoints_append]
    simpa only [firstPoints,lastWaypoint,List.cons_append,List.nil_append] using x
  | disable f dom disabled =>
    let points := firstPoints P b.L b.H f ++ [b.H,b.C]
    have hb := first_points_bounds P b h f valid dom
    let path := pathOfWaypoints b points
      (by
        intro z hz
        rcases List.mem_append.mp hz with hz | hz
        · exact hb z hz
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
          rcases hz with rfl | rfl <;> omega)
      (List.mem_append_left _ (by simp [firstPoints]))
      (List.mem_append_right _ (by simp))
      (by simp [points,last_waypoint_append,lastWaypoint])
    refine ⟨path,?_⟩
    have a := first_prefix_effect P b j h f valid dom
    rw [afterExit,if_neg disabled] at a
    have bb := effect_append P (leg_disabled P b.L b.H j) (leg_disabled P b.H b.C j)
    have x := effect_append P a bb
    change Effect P (.active j h) (waypoints b.O points) (.disabled j) [f]
    unfold points
    rw [waypoints_append]
    simpa [firstPoints,lastWaypoint,waypoints] using x

end Ohlc
