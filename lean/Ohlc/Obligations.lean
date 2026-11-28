import Ohlc.Composition

set_option autoImplicit false

namespace Ohlc

/-
The definitions below state remaining tasks. A definition of a proposition
is not a proof of that proposition. There are no theorem declarations here.
-/

/-- The missing tick-path reconstruction bridge, including the ordered stopped peaks. -/
def LocalCriticalReconstruction (P : Params) (prices : List Int) (G : Int)
    (r : Int → Int) : Prop :=
  ∀ (b : Candle), b.O ∈ prices → b.H ∈ prices →
    b.L ∈ prices → b.C ∈ prices → b.H ≤ G →
    ∀ (s s' : State), ValidAt P b.O s → PeakBound G s →
      s'.control = roundControl r s.control →
      ∀ path : CandlePath b, ∃ path' : CandlePath b,
        (runTicks P s' path'.ticks).control =
          roundControl r (runTicks P s path.ticks).control ∧
        exitPeaks P s' path'.ticks = (exitPeaks P s path.ticks).map r

/-- Concrete floor reconstruction target. It remains unproved. -/
def FloorReconstructionTarget (P : Params) (prices : List Int) (G : Int) : Prop :=
  P.E ≤ G → G ∈ prices →
    LocalCriticalReconstruction P prices G
      (fun x => lower P.E x (critical prices P.E P.d G))

/-- Concrete ceiling reconstruction target. It remains unproved. -/
def CeilingReconstructionTarget (P : Params) (prices : List Int) (G : Int) : Prop :=
  P.E ≤ G → G ∈ prices →
    LocalCriticalReconstruction P prices G
      (fun x => upper G x (critical prices P.E P.d G))

end Ohlc
