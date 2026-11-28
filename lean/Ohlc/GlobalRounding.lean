import Ohlc.EventTrace
import Ohlc.InstanceCritical

set_option autoImplicit false

namespace Ohlc

/-- Explicit tick lists distinguish executions having identical endpoint states. -/
inductive ScheduledRun (P : Params) :
    Int → State → List Candle → List (List Int) → Int → State → Prop where
  | nil (p : Int) (s : State) : ScheduledRun P p s [] [] p s
  | cons {p s b bs qs q t} (ho : b.O=p) (path : CandlePath b)
      (tail : ScheduledRun P b.C (runTicks P s path.ticks) bs qs q t) :
      ScheduledRun P p s (b::bs) (path.ticks::qs) q t

theorem scheduled_forget (P : Params) {p q : Int} {s t : State}
    {bars : List Candle} {ticks : List (List Int)}
    (run : ScheduledRun P p s bars ticks q t) : HorizonRun P p s bars q t := by
  induction run with
  | nil => exact .nil _ _
  | cons ho path tail ih => exact .cons ho path ih

theorem horizon_has_schedule (P : Params) {p q : Int} {s t : State}
    {bars : List Candle} (run : HorizonRun P p s bars q t) :
    ∃ ticks, ScheduledRun P p s bars ticks q t := by
  induction run with
  | nil => exact ⟨[],.nil _ _⟩
  | cons ho path tail ih =>
    obtain ⟨ticks,hr⟩ := ih
    exact ⟨path.ticks::ticks,.cons ho path hr⟩

theorem gains_append (P : Params) (xs ys : List Int) :
    gains P (xs++ys) = gains P xs + gains P ys := by
  induction xs with
  | nil => simp [gains]
  | cons x xs ih => simp only [List.cons_append,gains,ih,Int.add_assoc]

structure BoundaryMatch (P : Params) (G : Int) (r : Int → Int)
    (history : List Int) (s s' : State) : Prop where
  control : s'.control = roundControl r s.control
  original_cash : s.cash = gains P history
  rounded_cash : s'.cash = gains P (history.map r)
  ranges : ∀ f ∈ history, P.E ≤ f ∧ f ≤ G

/-- Every constructor stores a real pair of paths and exact per-candle event data. -/
inductive AlignedSchedules (P : Params) (G : Int) (r : Int → Int) :
    Int → State → State → List Int → List Candle →
      List (List Int) → List (List Int) → Int → State → State → Prop where
  | nil (p : Int) (s s' : State) (history : List Int)
      (boundary : BoundaryMatch P G r history s s') :
      AlignedSchedules P G r p s s' history [] [] [] p s s'
  | cons {p s s' history b bs qs qs' q t t'}
      (ho : b.O=p) (path path' : CandlePath b)
      (boundary : BoundaryMatch P G r history s s')
      (stops : exitPeaks P s' path'.ticks = (exitPeaks P s path.ticks).map r)
      (events : runEvents P s' path'.ticks = (runEvents P s path.ticks).map (roundEvent r))
      (classes : (runEvents P s' path'.ticks).map (classifyEvent P) =
        (runEvents P s path.ticks).map (classifyEvent P))
      (tail : AlignedSchedules P G r b.C
        (runTicks P s path.ticks) (runTicks P s' path'.ticks)
        (history ++ exitPeaks P s path.ticks) bs qs qs' q t t') :
      AlignedSchedules P G r p s s' history (b::bs)
        (path.ticks::qs) (path'.ticks::qs') q t t'

theorem aligned_runs (P : Params) {G : Int} {r : Int → Int}
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t') :
    ScheduledRun P p s bars qs q t ∧ ScheduledRun P p s' bars qs' q t' := by
  induction a with
  | nil => exact ⟨.nil _ _,.nil _ _⟩
  | cons ho path path' boundary stops events classes tail ih =>
    exact ⟨.cons ho path ih.1,.cons ho path' ih.2⟩

def boundaryLedger (P : Params) (s : State) (history : List Int) :
    List (List Int) → List (State × List Int)
  | [] => [(s,history)]
  | xs::xss => (s,history) :: boundaryLedger P (runTicks P s xs)
      (history++exitPeaks P s xs) xss

def stateSequence (P : Params) (s : State) : List (List Int) → List State
  | [] => [s]
  | xs::xss => s :: stateSequence P (runTicks P s xs) xss

universe u v

inductive ListRel {α : Type u} {β : Type v} (R : α → β → Prop) :
    List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} (head : R a b) (tail : ListRel R as bs) :
      ListRel R (a::as) (b::bs)

theorem aligned_all_boundaries (P : Params) {G : Int} {r : Int → Int}
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t') :
    ListRel (fun sh u => BoundaryMatch P G r sh.2 sh.1 u)
      (boundaryLedger P s history qs) (stateSequence P s' qs') := by
  induction a with
  | nil p s s' history boundary => exact .cons boundary .nil
  | cons ho path path' boundary stops events classes tail ih => exact .cons boundary ih

theorem global_critical_reconstruction (P : Params) (prices : List Int) (G : Int)
    (r : Int → Int) (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    {p q : Int} {s t : State} {bars : List Candle} {qs : List (List Int)}
    (run : ScheduledRun P p s bars qs q t)
    (observed : ∀ b ∈ bars, b.O ∈ prices ∧ b.H ∈ prices ∧
      b.L ∈ prices ∧ b.C ∈ prices ∧ b.H ≤ G)
    (valid : ValidAt P p s) (bound : PeakBound G s)
    (history : List Int) (s' : State) (boundary : BoundaryMatch P G r history s s') :
    ∃ qs' t', AlignedSchedules P G r p s s' history bars qs qs' q t t' := by
  induction run generalizing history s' with
  | nil => exact ⟨[],s',.nil _ _ _ _ boundary⟩
  | @cons p s b bs qs q t ho path tail ih =>
    obtain ⟨hO,hH,hL,hC,hHG⟩ := observed b List.mem_cons_self
    have vo : ValidAt P b.O s := by simpa only [ho] using valid
    have vs' := rounded_incoming_valid P R hO vo bound boundary.control
    obtain ⟨path',hout,hstops⟩ :=
      critical_reconstruction P prices G r R b hO hH hL hC hHG s s'
        vo bound boundary.control path
    have ub : ∀ y ∈ path.ticks, y ≤ G := by
      intro y hy
      have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
      omega
    have localranges := exit_peak_bounds P vo bound path.units ub
    have hevents := reconstructed_events P r b s s' path path' vo vs'
      boundary.control hout hstops
    have hclasses : (runEvents P s' path'.ticks).map (classifyEvent P) =
        (runEvents P s path.ticks).map (classifyEvent P) := by
      rw [hevents]
      apply classified_round_events P R
      intro j h hm
      have hp := exit_event_mem (runEvents P s path.ticks) j h hm
      rw [actual_event_peaks] at hp
      exact localranges h hp
    have next : BoundaryMatch P G r (history++exitPeaks P s path.ticks)
        (runTicks P s path.ticks) (runTicks P s' path'.ticks) := by
      constructor
      · exact hout
      · rw [run_cash_formula,boundary.original_cash,gains_append]
      · rw [run_cash_formula,boundary.rounded_cash,hstops,List.map_append,gains_append]
      · intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact boundary.ranges f hf
        · exact localranges f hf
    obtain ⟨qs',t',htail⟩ := ih
      (fun z hz => observed z (List.mem_cons_of_mem b hz))
      (candle_valid P b vo ⟨path,rfl⟩)
      (run_peak_bound P bound ub) _ _ next
    exact ⟨path'.ticks::qs',t',.cons ho path path' boundary hstops hevents hclasses htail⟩

def schedulePeaks (P : Params) (s : State) : List (List Int) → List Int
  | [] => []
  | xs::xss => exitPeaks P s xs ++ schedulePeaks P (runTicks P s xs) xss

theorem aligned_terminal (P : Params) {G : Int} {r : Int → Int}
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t') :
    BoundaryMatch P G r (history++schedulePeaks P s qs) t t' := by
  induction a with
  | nil p s s' history boundary => simpa only [schedulePeaks,List.append_nil] using boundary
  | cons ho path path' boundary stops events classes tail ih =>
    simpa only [schedulePeaks,List.append_assoc] using ih

theorem boundary_counts (P : Params) {G : Int} {r : Int → Int}
    {history : List Int} {s s' : State} (b : BoundaryMatch P G r history s s') :
    s'.control.entries = s.control.entries ∧
      s'.control.completed = s.control.completed ∧
      s'.control.isActive = s.control.isActive := by
  rw [b.control]
  exact ⟨round_entries r _,round_completed r _,round_inventory r _⟩

theorem boundary_quota (P : Params) {G : Int} {r : Int → Int}
    {history : List Int} {s s' : State} (b : BoundaryMatch P G r history s s') :
    s'.control = .disabled P.K ↔ s.control = .disabled P.K := by
  rw [b.control]
  exact round_disabled_iff r _ P.K

theorem boundary_below (P : Params) {G : Int} {r : Int → Int}
    {history : List Int} {s s' : State} (b : BoundaryMatch P G r history s s')
    (down : ∀ h, P.E ≤ h → h ≤ G → r h ≤ h) :
    s'.cash ≤ s.cash ∧ ∀ C, marked P C s' ≤ marked P C s := by
  have hc : s'.cash ≤ s.cash := by
    rw [b.original_cash,b.rounded_cash]
    apply gains_map_below
    intro h hh
    exact down h (b.ranges h hh).1 (b.ranges h hh).2
  exact ⟨hc,fun C => marked_cash_monotone P C s' s
    (by rw [b.control,round_inventory]) hc⟩

theorem boundary_above (P : Params) {G : Int} {r : Int → Int}
    {history : List Int} {s s' : State} (b : BoundaryMatch P G r history s s')
    (up : ∀ h, P.E ≤ h → h ≤ G → h ≤ r h) :
    s.cash ≤ s'.cash ∧ ∀ C, marked P C s ≤ marked P C s' := by
  have hc : s.cash ≤ s'.cash := by
    rw [b.original_cash,b.rounded_cash]
    apply gains_map_above
    intro h hh
    exact up h (b.ranges h hh).1 (b.ranges h hh).2
  exact ⟨hc,fun C => marked_cash_monotone P C s s'
    (by rw [b.control,round_inventory]) hc⟩

theorem aligned_below_all (P : Params) {G : Int} {r : Int → Int}
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t')
    (down : ∀ h, P.E ≤ h → h ≤ G → r h ≤ h) :
    ListRel (fun sh u => BoundaryMatch P G r sh.2 sh.1 u ∧
      u.cash ≤ sh.1.cash ∧ ∀ C, marked P C u ≤ marked P C sh.1)
      (boundaryLedger P s history qs) (stateSequence P s' qs') := by
  induction a with
  | nil p s s' history boundary => exact .cons ⟨boundary,boundary_below P boundary down⟩ .nil
  | cons ho path path' boundary stops events classes tail ih =>
    exact .cons ⟨boundary,boundary_below P boundary down⟩ ih

theorem aligned_above_all (P : Params) {G : Int} {r : Int → Int}
    {p q : Int} {s s' t t' : State} {history : List Int}
    {bars : List Candle} {qs qs' : List (List Int)}
    (a : AlignedSchedules P G r p s s' history bars qs qs' q t t')
    (up : ∀ h, P.E ≤ h → h ≤ G → h ≤ r h) :
    ListRel (fun sh u => BoundaryMatch P G r sh.2 sh.1 u ∧
      sh.1.cash ≤ u.cash ∧ ∀ C, marked P C sh.1 ≤ marked P C u)
      (boundaryLedger P s history qs) (stateSequence P s' qs') := by
  induction a with
  | nil p s s' history boundary => exact .cons ⟨boundary,boundary_above P boundary up⟩ .nil
  | cons ho path path' boundary stops events classes tail ih =>
    exact .cons ⟨boundary,boundary_above P boundary up⟩ ih

end Ohlc
