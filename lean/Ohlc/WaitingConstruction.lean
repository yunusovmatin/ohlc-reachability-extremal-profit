import Ohlc.LocalSummary

set_option autoImplicit false

namespace Ohlc

theorem waypoints_append (p : Int) (as bs : List Int) :
    waypoints p (as++bs) =
      waypoints p as ++ waypoints (lastWaypoint p as) bs := by
  induction as generalizing p with
  | nil => rfl
  | cons a as ih => simp only [List.cons_append,waypoints,lastWaypoint,ih,List.append_assoc]

def finishPoints (P : Params) (H C : Int) : Control → List Int
  | .waiting _ => if H < P.E then [H,C] else [C]
  | .active _ h => [P.E,h,C]
  | .disabled _ => [H,C]

def waitingPoints (P : Params) (L H C : Int) : List Int → Control → List Int
  | [],out => finishPoints P H C out
  | f::fs,out => [P.E,f,f-P.d,L] ++ waitingPoints P L H C fs out

theorem trade_cycle_effect (P : Params) (L f : Int) (j : Nat)
    (lo : L < P.E) (fe : P.E ≤ f) :
    Effect P (.waiting j) (waypoints L [P.E,f,f-P.d,L])
      (afterExit P (j+1) f) [f] := by
  have hd := P.distance_pos
  have a := leg_waiting_entry P L j lo
  have b := leg_active_up P P.E f (j+1) P.E (by omega) (by omega) fe
  have beq : max P.E f = f := by omega
  rw [beq] at b
  have c := leg_active_stop P f (j+1) f (Int.le_refl _) (by omega)
  have d : Effect P (afterExit P (j+1) f) (leg (f-P.d) L)
      (afterExit P (j+1) f) [] := by
    by_cases he : f-P.d < P.E ∧ j+1<P.K
    · simp only [afterExit,if_pos he]
      exact leg_waiting_below P _ _ _ he.1 lo
    · simp only [afterExit,if_neg he]
      exact leg_disabled P (f-P.d) L (j+1)
  have x := effect_append P a (effect_append P b (effect_append P c d))
  simpa only [waypoints,List.append_nil,List.nil_append] using x

theorem waiting_points_effect (P : Params) (L H C : Int)
    {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P L H C j ms out) (lo : L < P.E) :
    Effect P (.waiting j) (waypoints L (waitingPoints P L H C ms out)) out ms := by
  induction summary with
  | waiting j quota close =>
    by_cases hh : H < P.E
    · have a := leg_waiting_below P L H j lo hh
      have b := leg_waiting_below P H C j hh close
      simpa [waitingPoints,finishPoints,hh,waypoints] using effect_append P a b
    · simpa [waitingPoints,finishPoints,hh,waypoints] using
        leg_waiting_below P L C j lo close
  | active j h quota bounds =>
    have hd := P.distance_pos
    have a := leg_waiting_entry P L j lo
    have b := leg_active_up P P.E h (j+1) P.E (by omega) (by omega) (by omega)
    rw [show max P.E h = h by omega] at b
    have c := leg_active_safe_down P h C (j+1) h (by omega) (by omega) (by omega)
    simpa [waitingPoints,finishPoints,waypoints] using
      effect_append P a (effect_append P b c)
  | loss j f fs out quota domain eligible tail ih =>
    have a := trade_cycle_effect P L f j lo (by omega)
    rw [afterExit,if_pos eligible] at a
    have b := ih
    have x := effect_append P a b
    change Effect P (.waiting j)
      (waypoints L ([P.E,f,f-P.d,L] ++ waitingPoints P L H C fs out)) out (f::fs)
    rw [waypoints_append]
    simpa only [lastWaypoint,List.nil_append] using x
  | disable j f quota domain disabled =>
    have a := trade_cycle_effect P L f j lo (by omega)
    rw [afterExit,if_neg disabled] at a
    have b := effect_append P (leg_disabled P L H (j+1)) (leg_disabled P H C (j+1))
    have x := effect_append P a b
    simpa [waitingPoints,finishPoints,waypoints_append,lastWaypoint,waypoints] using x

theorem waiting_points_bounds (P : Params) (L H C : Int)
    {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P L H C j ms out) (lo : L < P.E)
    (hc : L ≤ C ∧ C ≤ H) :
    ∀ z ∈ waitingPoints P L H C ms out, L ≤ z ∧ z ≤ H := by
  have hd := P.distance_pos
  induction summary with
  | waiting j quota close =>
    by_cases he : H < P.E <;> simp only [waitingPoints,finishPoints,he,ite_true,ite_false]
    · intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl <;> omega
    · intro z hz
      have heq : z=C := by simpa using hz
      simpa [heq] using hc
  | active j h quota bounds =>
    intro z hz
    simp only [waitingPoints,finishPoints,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl | rfl <;> omega
  | loss j f fs out quota domain eligible tail ih =>
    intro z hz
    rcases List.mem_append.mp hz with hz | hz
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> omega
    · exact ih z hz
  | disable j f quota domain disabled =>
    intro z hz
    simp only [waitingPoints,finishPoints,List.mem_append,List.mem_cons,
      List.not_mem_nil,or_false] at hz
    rcases hz with (rfl | rfl | rfl | rfl) | (rfl | rfl) <;> omega

theorem waiting_finish_mem (P : Params) (L H C : Int) (ms : List Int) (out : Control)
    {z : Int} (hz : z ∈ finishPoints P H C out) :
    z ∈ waitingPoints P L H C ms out := by
  induction ms with
  | nil => exact hz
  | cons f fs ih => exact List.mem_append_right _ ih

theorem waiting_peak_mem (P : Params) (L H C : Int) (ms : List Int) (out : Control) :
    ∀ f ∈ ms, f ∈ waitingPoints P L H C ms out := by
  induction ms with
  | nil => simp
  | cons g gs ih =>
    intro f hf
    rcases List.mem_cons.mp hf with hf | hf
    · subst f
      exact List.mem_append_left _ (by simp)
    · exact List.mem_append_right _ (ih f hf)

def HighCovered (P : Params) (H : Int) (ms : List Int) (out : Control) : Prop :=
  H < P.E ∨ (∃ f ∈ ms, H ≤ f) ∨
    (∃ j h, out = .active j h ∧ H ≤ h) ∨
    (∃ j, out = .disabled j)

theorem waiting_high_mem (P : Params) (L H C : Int)
    {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P L H C j ms out) (lo : L < P.E)
    (hc : L ≤ C ∧ C ≤ H) (cover : HighCovered P H ms out) :
    H ∈ waitingPoints P L H C ms out := by
  have bounds := waiting_points_bounds P L H C summary lo hc
  rcases cover with he | ⟨f,hf,hge⟩ | ⟨k,h,hout,hge⟩ | ⟨k,hout⟩
  · cases out with
    | waiting k => exact waiting_finish_mem P L H C ms _ (by simp [finishPoints,he])
    | disabled k => exact waiting_finish_mem P L H C ms _ (by simp [finishPoints])
    | active k h =>
      have hb := bounds P.E (waiting_finish_mem P L H C ms _ (by simp [finishPoints]))
      omega
  · have hm := waiting_peak_mem P L H C ms out f hf
    have hb := bounds f hm
    have eq : f=H := by omega
    simpa [eq] using hm
  · subst out
    have hm : h ∈ waitingPoints P L H C ms (.active k h) :=
      waiting_finish_mem P L H C ms (.active k h) (by simp [finishPoints])
    have hb := bounds h hm
    have eq : h=H := by omega
    simpa [eq] using hm
  · subst out
    exact waiting_finish_mem P L H C ms (.disabled k) (by simp [finishPoints])

theorem waiting_points_end (P : Params) (p L H C : Int) (ms : List Int) (out : Control) :
    lastWaypoint p (waitingPoints P L H C ms out) = C := by
  induction ms generalizing p with
  | nil =>
    cases out <;> simp only [waitingPoints,finishPoints]
    · split <;> rfl
    · rfl
    · rfl
  | cons f fs ih =>
    change lastWaypoint p ([P.E,f,f-P.d,L] ++ waitingPoints P L H C fs out) = C
    exact ih L

theorem waiting_candle_construction (P : Params) (b : Candle)
    {j : Nat} {ms : List Int} {out : Control}
    (summary : WaitingSummary P b.L b.H b.C j ms out)
    (opening : b.O < P.E) (cover : HighCovered P b.H ms out) :
    ∃ path : CandlePath b, Effect P (.waiting j) path.ticks out ms := by
  have hlo : b.L < P.E := by have := b.open_bounds.1; omega
  let points := b.L :: waitingPoints P b.L b.H b.C ms out
  have pb := waiting_points_bounds P b.L b.H b.C summary hlo b.close_bounds
  have lh : b.L ≤ b.H := Int.le_trans b.open_bounds.1 b.open_bounds.2
  let path : CandlePath b := {
    ticks := waypoints b.O points
    units := waypoints_units ..
    bounds := waypoints_bounds b.O b.L b.H points b.open_bounds (by
      intro z hz
      rcases List.mem_cons.mp hz with hz | hz
      · subst z; exact ⟨Int.le_refl _,lh⟩
      · exact pb z hz)
    low_hit := waypoint_visited b.O points b.L List.mem_cons_self
    high_hit := waypoint_visited b.O points b.H
      (List.mem_cons_of_mem b.L (waiting_high_mem P b.L b.H b.C summary hlo b.close_bounds cover))
    closes := by
      simp only [waypoints_end,points,lastWaypoint,waiting_points_end]
  }
  refine ⟨path,?_⟩
  have a := leg_waiting_below P b.O b.L j opening hlo
  have x := effect_append P a (waiting_points_effect P b.L b.H b.C summary hlo)
  simpa only [path,points,waypoints,List.nil_append] using x

end Ohlc
