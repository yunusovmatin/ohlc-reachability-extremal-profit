import Ohlc.GraphTerminalTags
import Ohlc.TropicalSemantics

set_option autoImplicit false

namespace Ohlc
namespace BridgeCounterexample

open Weighted Tropical

def params : Params := ⟨3,3,1,by decide,by decide⟩

def candle : Candle := ⟨2,5,0,2,by decide,by decide⟩

def caseInstance : Instance := ⟨params,candle,[],by decide⟩

def edge3 : Code := .firstDisable 0 .waiting 3
def edge4 : Code := .firstDisable 0 .waiting 4
def edge5 : Code := .firstDisable 0 .waiting 5

theorem critical3 : (3 : Int)∈caseInstance.critical := by decide
theorem critical4 : (4 : Int)∈caseInstance.critical := by decide
theorem critical5 : (5 : Int)∈caseInstance.critical := by decide

theorem first_disable_legal (f : Int) (crit : f∈caseInstance.critical)
    (domain : 3≤f ∧ f≤5) : PhysicalEdge caseInstance (.firstDisable 0 .waiting f) := by
  refine ⟨?_,source_valid caseInstance,trivial⟩
  change (0 : Nat)<1 ∧ True ∧ f∈caseInstance.critical ∧ (max 3 (0+3)≤f ∧ f≤5)
  exact ⟨by decide,trivial,crit,domain⟩

theorem edge3_legal : PhysicalEdge caseInstance edge3 :=
  first_disable_legal 3 critical3 (by decide)
theorem edge4_legal : PhysicalEdge caseInstance edge4 :=
  first_disable_legal 4 critical4 (by decide)
theorem edge5_legal : PhysicalEdge caseInstance edge5 :=
  first_disable_legal 5 critical5 (by decide)

theorem walk3 : PhysicalWalk caseInstance sourceVertex [edge3] (.terminal .loss) 1 (-3) := by
  exact Walk.cons edge3_legal (.nil _)

theorem walk4 : PhysicalWalk caseInstance sourceVertex [edge4] (.terminal .loss) 1 (-2) := by
  exact Walk.cons edge4_legal (.nil _)

theorem walk5 : PhysicalWalk caseInstance sourceVertex [edge5] (.terminal .loss) 1 (-1) := by
  exact Walk.cons edge5_legal (.nil _)

theorem accepted3 : Accepted caseInstance .quotaLoss [edge3] 1 (-3) :=
  ⟨walk3,by change (1 : Nat)=1; rfl⟩

theorem accepted4 : Accepted caseInstance .quotaLoss [edge4] 1 (-2) :=
  ⟨walk4,by change (1 : Nat)=1; rfl⟩

theorem accepted5 : Accepted caseInstance .quotaLoss [edge5] 1 (-1) :=
  ⟨walk5,by change (1 : Nat)=1; rfl⟩

theorem gapless : GaplessFrom caseInstance.first.O caseInstance.bars := ⟨rfl,trivial⟩

/-- Opening price 2 is already processed, as in the unchanged model. -/
def ticks3 : List Int := [3,2,1,0,1,2,3,4,5,4,3,2]
def ticks4 : List Int := [3,4,3,2,1,0,1,2,3,4,5,4,3,2]
def ticks5 : List Int := [3,4,5,4,3,2,1,0,1,2]

def path3 : CandlePath candle where
  ticks := ticks3
  units := by simp [UnitWalkFrom,UnitStep,candle,ticks3]
  bounds := by intro p hp; simp [candle,ticks3] at hp; dsimp [candle]; omega
  low_hit := by decide
  high_hit := by decide
  closes := by decide

def path4 : CandlePath candle where
  ticks := ticks4
  units := by simp [UnitWalkFrom,UnitStep,candle,ticks4]
  bounds := by intro p hp; simp [candle,ticks4] at hp; dsimp [candle]; omega
  low_hit := by decide
  high_hit := by decide
  closes := by decide

def path5 : CandlePath candle where
  ticks := ticks5
  units := by simp [UnitWalkFrom,UnitStep,candle,ticks5]
  bounds := by intro p hp; simp [candle,ticks5] at hp; dsimp [candle]; omega
  low_hit := by decide
  high_hit := by decide
  closes := by decide

theorem ticks3_final : runTicks params initial ticks3=⟨.disabled 1,-3⟩ := by decide
theorem ticks4_final : runTicks params initial ticks4=⟨.disabled 1,-2⟩ := by decide
theorem ticks5_final : runTicks params initial ticks5=⟨.disabled 1,-1⟩ := by decide

theorem ticks3_peaks : exitPeaks params initial ticks3=[3] := by decide
theorem ticks4_peaks : exitPeaks params initial ticks4=[4] := by decide
theorem ticks5_peaks : exitPeaks params initial ticks5=[5] := by decide

theorem ticks3_marked : marked params candle.C (runTicks params initial ticks3)= -3 := by decide
theorem ticks4_marked : marked params candle.C (runTicks params initial ticks4)= -2 := by decide
theorem ticks5_marked : marked params candle.C (runTicks params initial ticks5)= -1 := by decide

theorem witnesses_have_no_padding :
    paddingCount [edge3]=0 ∧ paddingCount [edge4]=0 ∧ paddingCount [edge5]=0 := by decide

theorem matrix_one_cost {n : Nat} (A : Matrix n) (i j : Fin n) (w : Int)
    (walk : MatrixWalk A i 1 j w) : A i j=.finite w := by
  cases walk with
  | snoc before edge =>
    cases before
    simpa only [Int.zero_add] using edge

theorem matrix_one_cost_unique {n : Nat} (A : Matrix n) (i j : Fin n) (x y : Int)
    (left : MatrixWalk A i 1 j x) (right : MatrixWalk A i 1 j y) : x=y := by
  exact Weight.finite.inj ((matrix_one_cost A i j x left).symm.trans
    (matrix_one_cost A i j y right))

/-- Task 4's equal-cost statement for every physical walk, at T=1 only. -/
def AllWalkEqualCost {n : Nat} (A : Matrix n) (s t : Fin n) : Prop :=
  ∀ (es : List Code) (w : Int),
    PhysicalWalk caseInstance sourceVertex es (.terminal .loss) 1 w →
    MatrixWalk A s 1 t w

/-- No matrix whatsoever can satisfy the requested statement, even on accepted D_1 walks. -/
theorem no_all_walk_equal_cost {n : Nat} (A : Matrix n) (s t : Fin n) :
    ¬ AllWalkEqualCost A s t := by
  intro allWalks
  have first := allWalks [edge3] (-3) walk3
  have second := allWalks [edge4] (-2) walk4
  have impossible := matrix_one_cost_unique A s t (-3) (-2) first second
  omega

/-- The same failure already holds after restricting to accepted conditional D_K walks. -/
theorem no_accepted_equal_cost {n : Nat} (A : Matrix n) (s t : Fin n) :
    ¬ (∀ es w, Accepted caseInstance .quotaLoss es 1 w → MatrixWalk A s 1 t w) := by
  intro allWalks
  have impossible := matrix_one_cost_unique A s t (-3) (-2)
    (allWalks [edge3] (-3) accepted3) (allWalks [edge4] (-2) accepted4)
  omega

/-- Root includes actual OHLC tick witnesses and the preserved accepted graph semantics. -/
theorem bridge_obstruction {n : Nat} (A : Matrix n) (s t : Fin n) :
    (∃ p3 p4 : CandlePath candle,
      runTicks params initial p3.ticks=⟨.disabled 1,-3⟩ ∧
      runTicks params initial p4.ticks=⟨.disabled 1,-2⟩) ∧
    Accepted caseInstance .quotaLoss [edge3] 1 (-3) ∧
    Accepted caseInstance .quotaLoss [edge4] 1 (-2) ∧
    ¬ AllWalkEqualCost A s t :=
  ⟨⟨path3,path4,ticks3_final,ticks4_final⟩,accepted3,accepted4,no_all_walk_equal_cost A s t⟩

end BridgeCounterexample
end Ohlc
