import Ohlc.BitEncoding

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

theorem abs_interval (z : Int) (m : Nat) : z.natAbs≤m ↔ -(m:Int)≤z ∧ z≤(m:Int) := by
  cases z <;> simp only [Int.natAbs,Int.ofNat_eq_coe,Int.negSucc_eq] <;> omega

theorem interval_abs (x lo hi : Int) (m : Nat) (hl : lo.natAbs≤m) (hh : hi.natAbs≤m)
    (hx : lo≤x ∧ x≤hi) : x.natAbs≤m := by
  have l := (abs_interval lo m).mp hl
  have h := (abs_interval hi m).mp hh
  apply (abs_interval x m).mpr
  omega

theorem global_high_magnitude (I : Instance) (b : Nat) (h : InputFits I b) :
    I.globalHigh.natAbs≤2^b := Nat.le_of_lt (input_observed_magnitude I b h _ (global_high_observed I))

theorem candle_fields_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (c : Candle) (hc : c∈I.bars) :
    c.O.natAbs≤2^b ∧ c.H.natAbs≤2^b ∧ c.L.natAbs≤2^b ∧ c.C.natAbs≤2^b := by
  have all : ∀p∈[c.O,c.H,c.L,c.C],p.natAbs≤2^b := by
    intro p hp
    apply Nat.le_of_lt (input_observed_magnitude I b h p _)
    exact List.mem_flatMap.mpr ⟨c,hc,hp⟩
  exact ⟨all _ (by simp),all _ (by simp),all _ (by simp),all _ (by simp)⟩

theorem bar_member (I : Instance) (i : Nat) : bar I i∈I.bars := by
  cases value : I.bars[i]? with
  | none => simpa only [bar,value,Option.getD_none] using (List.mem_cons_self : I.first∈I.bars)
  | some c => simpa only [bar,value,Option.getD_some] using List.mem_of_getElem? value

theorem boundary_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (i : Nat) :
    (boundaryPrice I i).natAbs≤2^b := by
  cases i with
  | zero => exact (candle_fields_magnitude I b h I.first List.mem_cons_self).1
  | succ i => exact (candle_fields_magnitude I b h (bar I i) (bar_member I i)).2.2.2

theorem critical_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (x : Int) (hx : x∈I.critical) : x.natAbs≤2^b := by
  have clipped := critical_clipped hx
  exact interval_abs x I.params.E I.globalHigh (2^b)
    (Nat.le_of_lt (input_entry_magnitude I b h)) (global_high_magnitude I b h) clipped

theorem floor_peak_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (x : Int) :
    (I.floorPeak x).natAbs≤2^b := by
  rcases lower_member_or_base I.params.E x I.critical with mem | eq
  · exact critical_magnitude I b h _ mem
  · change (lower I.params.E x I.critical).natAbs≤2^b
    rw [eq]; exact Nat.le_of_lt (input_entry_magnitude I b h)

theorem ceiling_peak_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (x : Int) :
    (I.ceilPeak x).natAbs≤2^b := by
  rcases upper_member_or_base I.globalHigh x I.critical with mem | eq
  · exact critical_magnitude I b h _ mem
  · change (upper I.globalHigh x I.critical).natAbs≤2^b
    rw [eq]; exact global_high_magnitude I b h

theorem profile_magnitude (p d : Int) (m : Nat) (hp : p.natAbs≤m) (hd : d.natAbs≤m)
    (x : Int) (hx : x∈[p-1,p,p+1,p+d-1,p+d,p+d+1]) : x.natAbs≤2*m+1 := by
  have pm := Int.natAbs_sub_le p 1
  have pp := Int.natAbs_add_le p 1
  have pd := Int.natAbs_add_le p d
  have dm := Int.natAbs_sub_le (p+d) 1
  have dp := Int.natAbs_add_le (p+d) 1
  simp only [Int.natAbs_one] at pm pp dm dp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem raw_critical_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (x : Int) (hx : x∈rawCritical (observedPrices I.bars) I.params.E I.params.d) :
    x.natAbs≤2*(2^b)+1 := by
  have he := Nat.le_of_lt (input_entry_magnitude I b h)
  have hd := Nat.le_of_lt (input_distance_magnitude I b h)
  rcases List.mem_append.mp hx with first | later
  · have profile := profile_magnitude I.params.E I.params.d (2^b) he hd x
    apply profile
    simp only [List.mem_cons,List.not_mem_nil,or_false] at first ⊢
    rcases first with rfl | rfl | rfl <;> simp
  · obtain ⟨p,mem,profile⟩ := List.mem_flatMap.mp later
    exact profile_magnitude p I.params.d (2^b)
      (Nat.le_of_lt (input_observed_magnitude I b h p mem)) hd x profile

theorem stop_price_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (peak : Int)
    (hp : peak∈I.critical) : (peak-I.params.d).natAbs≤2*(2^b) := by
  have p := critical_magnitude I b h peak hp
  have d := input_distance_magnitude I b h
  have sub := Int.natAbs_sub_le peak I.params.d
  omega

theorem stopped_gain_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (peak : Int)
    (hp : peak∈I.critical) : (peak-I.params.E-I.params.d).natAbs≤3*(2^b) := by
  have p := critical_magnitude I b h peak hp
  have e := input_entry_magnitude I b h
  have d := input_distance_magnitude I b h
  have first := Int.natAbs_sub_le peak I.params.E
  have second := Int.natAbs_sub_le (peak-I.params.E) I.params.d
  omega

theorem marking_gain_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (l : Live) :
    (mark I.params (boundaryPrice I (N I)) l).natAbs≤2*(2^b) := by
  cases l with
  | waiting => simp [mark]
  | active peak =>
    have c := boundary_magnitude I b h (N I)
    have e := input_entry_magnitude I b h
    have sub := Int.natAbs_sub_le (boundaryPrice I (N I)) I.params.E
    change (boundaryPrice I (N I)-I.params.E).natAbs≤2*(2^b)
    omega

theorem physical_edge_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (e : Code) (legal : PhysicalEdge I e) : (weight I e).natAbs≤3*(2^b) := by
  have guard := legal.1
  cases e with
  | firstLoss i l f => exact stopped_gain_magnitude I b h f guard.2.2.1
  | firstDisable i l f => exact stopped_gain_magnitude I b h f guard.2.2.1
  | repeatLoss i z f => exact stopped_gain_magnitude I b h f guard.2.1
  | repeatDisable i z f => exact stopped_gain_magnitude I b h f guard.2.1
  | marking l =>
    have m := marking_gain_magnitude I b h l
    change (mark I.params (boundaryPrice I (N I)) l).natAbs≤3*(2^b)
    omega
  | _ => simp [weight]

theorem legal_edge_magnitude (I : Instance) (b : Nat) (h : InputFits I b)
    (c : Component) (pad : Bool) (e : Code) (legal : Bridge.Legal I c pad e) :
    (weight I e).natAbs≤3*(2^b) := by
  cases pad with
  | false => exact physical_edge_magnitude I b h e legal
  | true =>
    rcases legal with physical | ⟨rfl,_⟩
    · exact physical_edge_magnitude I b h e physical
    · simp [weight]

end Bit
end Ohlc
