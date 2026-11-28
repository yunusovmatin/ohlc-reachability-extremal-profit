import Ohlc.GlobalRounding

set_option autoImplicit false

namespace Ohlc

structure DetailedExecution (I : Instance) where
  ticks : List (List Int)
  finalPrice : Int
  terminal : State
  run : ScheduledRun I.params I.first.O initial I.bars ticks finalPrice terminal

def DetailedExecution.forget (I : Instance) (e : DetailedExecution I) : Execution I :=
  ⟨e.finalPrice,e.terminal,scheduled_forget I.params e.run⟩

theorem execution_has_detail (I : Instance) (e : Execution I) :
    ∃ d : DetailedExecution I, d.finalPrice=e.finalPrice ∧ d.terminal=e.terminal := by
  obtain ⟨ticks,hr⟩ := horizon_has_schedule I.params e.run
  exact ⟨⟨ticks,e.finalPrice,e.terminal,hr⟩,rfl,rfl⟩

theorem initial_boundary (P : Params) (G : Int) (r : Int → Int) :
    BoundaryMatch P G r [] initial initial := by
  exact ⟨rfl,rfl,rfl,by simp⟩

theorem no_entry_alignment (P : Params) (G : Int) (r : Int → Int)
    {p q : Int} {s t : State} {bars : List Candle} {qs : List (List Int)}
    (run : ScheduledRun P p s bars qs q t) (hs : s=initial)
    (highs : ∀ b ∈ bars, b.H<P.E) :
    AlignedSchedules P G r p s s [] bars qs qs q t t := by
  induction run with
  | nil =>
    rw [hs]
    exact .nil _ _ _ _ (initial_boundary P G r)
  | @cons p s b bs qs q t ho path tail ih =>
    subst s
    have hh := highs b List.mem_cons_self
    have vt : ValidAt P b.O initial := initial_valid P (by have := b.open_bounds.2; omega)
    have none := run_waiting_avoids_entry P 0 0 path.ticks (by
      intro y hy
      have hb := (path.bounds y (List.mem_cons_of_mem b.O hy)).2
      omega)
    have eq : runTicks P initial path.ticks = initial := none.1
    have stops : exitPeaks P initial path.ticks = [] := none.2
    have events : runEvents P initial path.ticks = [] := by
      rw [run_events_script P b.O initial path.ticks vt path.units,stops,eq]
      rfl
    have ht := ih eq (fun z hz => highs z (List.mem_cons_of_mem b hz))
    apply AlignedSchedules.cons ho path path (initial_boundary P G r)
    · simp only [stops,List.map_nil]
    · simp only [events,List.map_nil]
    · rfl
    · simpa only [stops,List.append_nil] using ht

def Normalises (I : Instance) (r : Int → Int)
    (original rounded : DetailedExecution I) : Prop :=
  rounded.finalPrice=original.finalPrice ∧
    AlignedSchedules I.params I.globalHigh r I.first.O initial initial []
      I.bars original.ticks rounded.ticks original.finalPrice
      original.terminal rounded.terminal

theorem instance_normalisation (I : Instance) (e : DetailedExecution I)
    (r : Int → Int)
    (maps : I.params.E ≤ I.globalHigh →
      RoundSpec I.critical I.params.E I.globalHigh r) :
    ∃ e' : DetailedExecution I, Normalises I r e e' := by
  by_cases he : I.params.E ≤ I.globalHigh
  · have observed : ∀ b ∈ I.bars, b.O ∈ observedPrices I.bars ∧
        b.H ∈ observedPrices I.bars ∧ b.L ∈ observedPrices I.bars ∧
        b.C ∈ observedPrices I.bars ∧ b.H ≤ I.globalHigh := by
      intro b hb
      have all : ∀ x ∈ [b.O,b.H,b.L,b.C], x ∈ observedPrices I.bars := by
        intro x hx
        exact List.mem_flatMap.mpr ⟨b,hb,hx⟩
      exact ⟨all _ (by simp),all _ (by simp),all _ (by simp),all _ (by simp),
        global_high_bounds I b hb⟩
    obtain ⟨qs',t',a⟩ := global_critical_reconstruction I.params (observedPrices I.bars)
      I.globalHigh r (maps he) e.run observed
      (initial_valid I.params I.start_below_entry) (by trivial)
      [] initial (initial_boundary I.params I.globalHigh r)
    let e' : DetailedExecution I :=
      ⟨qs',e.finalPrice,t',(aligned_runs I.params a).2⟩
    exact ⟨e',rfl,a⟩
  · have highs : ∀ b ∈ I.bars, b.H<I.params.E := by
      intro b hb
      have hi := global_high_bounds I b hb
      omega
    exact ⟨e,rfl,no_entry_alignment I.params I.globalHigh r e.run rfl highs⟩

theorem floor_normalisation (I : Instance) (e : DetailedExecution I) :
    ∃ e' : DetailedExecution I, Normalises I I.floorPeak e e' :=
  instance_normalisation I e I.floorPeak (instance_floor_spec I)

theorem ceiling_normalisation (I : Instance) (e : DetailedExecution I) :
    ∃ e' : DetailedExecution I, Normalises I I.ceilPeak e e' :=
  instance_normalisation I e I.ceilPeak (instance_ceil_spec I)

theorem floor_all_boundaries (I : Instance) (e e' : DetailedExecution I)
    (n : Normalises I I.floorPeak e e') :
    ListRel (fun sh u => BoundaryMatch I.params I.globalHigh I.floorPeak sh.2 sh.1 u ∧
      u.cash ≤ sh.1.cash ∧ ∀ C, marked I.params C u ≤ marked I.params C sh.1)
      (boundaryLedger I.params initial [] e.ticks)
      (stateSequence I.params initial e'.ticks) :=
  aligned_below_all I.params n.2 (fun _h he _ => lower_le _ _ _ he)

theorem ceiling_all_boundaries (I : Instance) (e e' : DetailedExecution I)
    (n : Normalises I I.ceilPeak e e') :
    ListRel (fun sh u => BoundaryMatch I.params I.globalHigh I.ceilPeak sh.2 sh.1 u ∧
      sh.1.cash ≤ u.cash ∧ ∀ C, marked I.params C sh.1 ≤ marked I.params C u)
      (boundaryLedger I.params initial [] e.ticks)
      (stateSequence I.params initial e'.ticks) :=
  aligned_above_all I.params n.2 (fun _h _ hg => upper_ge _ _ _ hg)

/-- Lemma 9.1: both real executions, all-candle alignment, exact cash, signs and extrema order. -/
theorem lemma_9_1 (I : Instance) (e : DetailedExecution I) :
    ∃ down up : DetailedExecution I,
      Normalises I I.floorPeak e down ∧ Normalises I I.ceilPeak e up ∧
      down.terminal.cash ≤ e.terminal.cash ∧ e.terminal.cash ≤ up.terminal.cash ∧
      marked I.params down.finalPrice down.terminal ≤ marked I.params e.finalPrice e.terminal ∧
      marked I.params e.finalPrice e.terminal ≤ marked I.params up.finalPrice up.terminal ∧
      (down.terminal.control=.disabled I.params.K ↔ e.terminal.control=.disabled I.params.K) ∧
      (up.terminal.control=.disabled I.params.K ↔ e.terminal.control=.disabled I.params.K) := by
  obtain ⟨down,hd⟩ := floor_normalisation I e
  obtain ⟨up,hu⟩ := ceiling_normalisation I e
  have bd := aligned_terminal I.params hd.2
  have bu := aligned_terminal I.params hu.2
  have dl := boundary_below I.params bd (fun _h he _ => lower_le _ _ _ he)
  have ul := boundary_above I.params bu (fun _h _ hg => upper_ge _ _ _ hg)
  exact ⟨down,up,hd,hu,dl.1,ul.1,
    by simpa only [hd.1] using dl.2 e.finalPrice,
    by simpa only [hu.1] using ul.2 e.finalPrice,
    boundary_quota I.params bd,boundary_quota I.params bu⟩

end Ohlc
