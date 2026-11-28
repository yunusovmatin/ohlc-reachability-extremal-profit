import Ohlc.Reconstruction

set_option autoImplicit false

namespace Ohlc

inductive TradeEvent where
  | entry (index : Nat)
  | exit (index : Nat) (peak : Int)
  deriving DecidableEq, Repr

def roundEvent (r : Int → Int) : TradeEvent → TradeEvent
  | .entry j => .entry j
  | .exit j h => .exit j (r h)

def tickEvents (P : Params) (s : State) (y : Int) : List TradeEvent :=
  match s.control with
  | .waiting j => if y=P.E then [.entry (j+1)] else []
  | .active j h => if y=h-P.d then [.exit j h] else []
  | .disabled _ => []

def runEvents (P : Params) : State → List Int → List TradeEvent
  | _,[] => []
  | s,y::ys => tickEvents P s y ++ runEvents P (tick P s y) ys

/-- The unique alternating event word from the ordered stop list and endpoint modes. -/
def traceScript : Control → List Int → Control → List TradeEvent
  | .waiting _,[],.active k _ => [.entry k]
  | _,[],_ => []
  | .waiting j,h::hs,out =>
      .entry (j+1) :: .exit (j+1) h :: traceScript (.waiting (j+1)) hs out
  | .active j _,h::hs,out => .exit j h :: traceScript (.waiting j) hs out
  | .disabled _,_::_,_ => []

theorem disabled_events_empty (P : Params) (j : Nat) (R : Int) (xs : List Int) :
    runEvents P ⟨.disabled j,R⟩ xs = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => exact ih

theorem run_events_script (P : Params) (p : Int) (s : State) (xs : List Int)
    (valid : ValidAt P p s) (units : UnitWalkFrom p xs) :
    runEvents P s xs =
      traceScript s.control (exitPeaks P s xs) (runTicks P s xs).control := by
  induction xs generalizing p s with
  | nil =>
    obtain ⟨ctl,R⟩ := s
    cases ctl <;> rfl
  | cons y ys ih =>
    have vt := tick_valid P valid units.1
    have hi := ih y (tick P s y) vt units.2
    obtain ⟨ctl,R⟩ := s
    cases ctl with
    | waiting j =>
      by_cases he : y=P.E
      · have eq : tick P ⟨.waiting j,R⟩ y = ⟨.active (j+1) P.E,R⟩ := by
          simp [tick,he]
        rw [eq] at hi vt
        cases hx : exitPeaks P ⟨.active (j+1) P.E,R⟩ ys with
        | nil =>
          obtain ⟨f,hf,_,_,_,_⟩ := no_exits_active P y (j+1) P.E R ys vt units.2 hx
          simp only [runEvents,tickEvents,if_pos he,eq,exitPeaks,stopPeak,
            runTicks,hi,hx,hf,traceScript,List.singleton_append]
        | cons f fs =>
          simp only [runEvents,tickEvents,if_pos he,eq,exitPeaks,stopPeak,
            runTicks,hi,hx,traceScript,List.singleton_append]
      · have eq := waiting_nonentry P j R y he
        simpa only [runEvents,tickEvents,he,if_false,List.nil_append,
          exitPeaks,stopPeak,runTicks,eq] using hi
    | active j h =>
      by_cases he : y=h-P.d
      · by_cases elig : h-P.d<P.E ∧ j<P.K
        · have eq : tick P ⟨.active j h,R⟩ y =
              ⟨.waiting j,R+(h-P.d-P.E)⟩ := by simp [tick,he,elig]
          rw [eq] at hi
          simp only [runEvents,tickEvents,if_pos he,exitPeaks,stopPeak,runTicks,
            hi,eq,traceScript,List.singleton_append]
        · have eq : tick P ⟨.active j h,R⟩ y =
              ⟨.disabled j,R+(h-P.d-P.E)⟩ := by simp [tick,he,elig]
          simp only [runEvents,tickEvents,if_pos he,eq,exitPeaks,stopPeak,runTicks,
            disabled_events_empty,disabled_exits_empty,disabled_run_absorbs,traceScript,
            List.singleton_append]
      · have eq := no_stop_peak_update P j h R y he
        rw [eq] at hi
        simp only [runEvents,tickEvents,he,if_false,List.nil_append,
          exitPeaks,stopPeak,runTicks,eq]
        rw [hi]
        cases hx : exitPeaks P ⟨.active j (max h y),R⟩ ys <;> rfl
    | disabled j =>
      simp [runEvents,tickEvents,tick,exitPeaks,stopPeak,disabled_events_empty,
        disabled_exits_empty,disabled_run_absorbs,traceScript]

theorem trace_script_round (r : Int → Int) (c : Control) (ms : List Int) (out : Control) :
    traceScript (roundControl r c) (ms.map r) (roundControl r out) =
      (traceScript c ms out).map (roundEvent r) := by
  induction ms generalizing c with
  | nil => cases c <;> cases out <;> rfl
  | cons f fs ih =>
    cases c with
    | waiting j =>
      simp only [roundControl,List.map_cons,traceScript,roundEvent]
      rw [← ih (.waiting (j+1))]
      rfl
    | active j h =>
      simp only [roundControl,List.map_cons,traceScript,roundEvent]
      rw [← ih (.waiting j)]
      rfl
    | disabled j => rfl

def eventPeaks : List TradeEvent → List Int
  | [] => []
  | .entry _ :: es => eventPeaks es
  | .exit _ h :: es => h :: eventPeaks es

theorem event_peaks_append (a b : List TradeEvent) :
    eventPeaks (a++b) = eventPeaks a ++ eventPeaks b := by
  induction a with
  | nil => rfl
  | cons e es ih => cases e <;> simp only [List.cons_append,eventPeaks,ih]

theorem actual_event_peaks (P : Params) (s : State) (xs : List Int) :
    eventPeaks (runEvents P s xs) = exitPeaks P s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons y ys ih =>
    simp only [runEvents,event_peaks_append,ih]
    obtain ⟨ctl,R⟩ := s
    cases ctl with
    | waiting j =>
      by_cases he : y=P.E <;> simp [tickEvents,he,eventPeaks,exitPeaks,stopPeak]
    | active j h =>
      by_cases he : y=h-P.d <;> simp [tickEvents,he,eventPeaks,exitPeaks,stopPeak]
    | disabled j => rfl

theorem exit_event_mem (es : List TradeEvent) (j : Nat) (h : Int)
    (he : TradeEvent.exit j h ∈ es) : h ∈ eventPeaks es := by
  induction es with
  | nil => simp at he
  | cons e es ih =>
    rcases List.mem_cons.mp he with head | tail
    · subst e; exact List.mem_cons_self
    · cases e with
      | entry k => exact ih tail
      | exit k f => exact List.mem_cons_of_mem f (ih tail)

inductive ClassifiedEvent where
  | entry (index : Nat)
  | exit (index : Nat) (losing : Bool)
  deriving DecidableEq, Repr

def classifyEvent (P : Params) : TradeEvent → ClassifiedEvent
  | .entry j => .entry j
  | .exit j h => .exit j (decide (h-P.d<P.E))

theorem classified_round_events (P : Params) {prices : List Int} {G : Int}
    {r : Int → Int} (R : RoundSpec (critical prices P.E P.d G) P.E G r)
    (es : List TradeEvent)
    (ranges : ∀ j h, TradeEvent.exit j h ∈ es → P.E ≤ h ∧ h ≤ G) :
    (es.map (roundEvent r)).map (classifyEvent P) = es.map (classifyEvent P) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have ht := ih (fun j h hh => ranges j h (List.mem_cons_of_mem e hh))
    have heq : classifyEvent P (roundEvent r e) = classifyEvent P e := by
      cases e with
      | entry j => rfl
      | exit j h =>
        have signs := loss_classification_preserved R (ranges j h List.mem_cons_self)
        by_cases he : h-P.d<P.E
        · have hr : r h-P.d<P.E := by omega
          simp [classifyEvent,roundEvent,he,hr]
        · have hr : ¬ r h-P.d<P.E := by omega
          simp [classifyEvent,roundEvent,he,hr]
    simp only [List.map_cons,heq,ht]

def rearmDecision (P : Params) : ClassifiedEvent → Option Bool
  | .entry _ => none
  | .exit j losing => some (losing && decide (j<P.K))

theorem exit_decision_exact (P : Params) (j : Nat) (h : Int) :
    rearmDecision P (classifyEvent P (.exit j h)) =
      some (decide (h-P.d<P.E ∧ j<P.K)) := by
  by_cases hl : h-P.d<P.E <;> by_cases hj : j<P.K <;>
    simp [rearmDecision,classifyEvent,hl,hj]

theorem quota_decisions_preserved (P : Params) (es es' : List TradeEvent)
    (classes : es'.map (classifyEvent P) = es.map (classifyEvent P)) :
    (es'.map (classifyEvent P)).map (rearmDecision P) =
      (es.map (classifyEvent P)).map (rearmDecision P) := by
  rw [classes]

theorem reconstructed_events (P : Params) (r : Int → Int) (b : Candle)
    (s s' : State) (path path' : CandlePath b)
    (valid : ValidAt P b.O s) (valid' : ValidAt P b.O s')
    (incoming : s'.control = roundControl r s.control)
    (outgoing : (runTicks P s' path'.ticks).control =
      roundControl r (runTicks P s path.ticks).control)
    (stops : exitPeaks P s' path'.ticks = (exitPeaks P s path.ticks).map r) :
    runEvents P s' path'.ticks = (runEvents P s path.ticks).map (roundEvent r) := by
  rw [run_events_script P b.O s' path'.ticks valid' path'.units,
    run_events_script P b.O s path.ticks valid path.units,incoming,stops,outgoing]
  exact trace_script_round ..

end Ohlc
