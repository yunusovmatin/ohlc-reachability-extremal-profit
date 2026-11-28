import Ohlc.BridgeMax
import Ohlc.BridgeCounterexample

set_option autoImplicit false
namespace Ohlc
namespace Bridge
namespace Regression
open Weighted Tropical BridgeCounterexample

abbrev I := caseInstance
def start : Index I := encode I sourceVertex (source_valid I)
def finish : Index I := encode I (.terminal .loss) trivial
theorem decode_start : decode I start=sourceVertex := decode_encode I _ _
theorem decode_finish : decode I finish=.terminal .loss := decode_encode I _ _

theorem support3 : Support I .quotaLoss false start finish 1 (-3) := by
  refine ⟨[edge3],?_⟩
  change PhysicalWalk I (decode I start) [edge3] (decode I finish) 1 (-3)
  rw [decode_start,decode_finish]
  exact walk3
theorem support4 : Support I .quotaLoss false start finish 1 (-2) := by
  refine ⟨[edge4],?_⟩
  change PhysicalWalk I (decode I start) [edge4] (decode I finish) 1 (-2)
  rw [decode_start,decode_finish]
  exact walk4
theorem support5 : Support I .quotaLoss false start finish 1 (-1) := by
  refine ⟨[edge5],?_⟩
  change PhysicalWalk I (decode I start) [edge5] (decode I finish) 1 (-1)
  rw [decode_start,decode_finish]
  exact walk5

theorem source_zero_impossible (e : Code) (legal : PhysicalEdge I e)
    (src : source I e=sourceVertex) : resource e=1 := by
  cases e with
  | noStop i l =>
    simp only [source,sourceVertex,Vertex.boundary.injEq] at src
    obtain ⟨rfl,rfl⟩ := src
    have bad := legal.1.2.2
    change (5 : Int)<3 ∨ ((3 : Int)≤5 ∧ (5 : Int)-3<2) at bad
    omega
  | firstLoss i l f => rfl
  | firstDisable i l f => rfl
  | repeatLoss i z f => simp [source,sourceVertex] at src
  | repeatDisable i z f => simp [source,sourceVertex] at src
  | finishWaiting i => simp [source,sourceVertex] at src
  | finishActive i z h => simp [source,sourceVertex] at src
  | marking l =>
    change Vertex.boundary 1 l=Vertex.boundary 0 .waiting at src
    simp at src
  | padding t => exact False.elim legal.1

theorem one_edge_bounds (e : Code) (legal : PhysicalEdge I e) (one : resource e=1) :
    (-3 : Int)≤weight I e ∧ weight I e≤ -1 := by
  have crit : ∀ f∈I.critical, (3 : Int)≤f ∧ f≤5 := by
    intro f hf
    exact critical_clipped hf
  cases e with
  | noStop i l => simp [resource] at one
  | finishWaiting i => simp [resource] at one
  | finishActive i z h => simp [resource] at one
  | marking l => simp [resource] at one
  | padding t => exact False.elim legal.1
  | firstLoss i l f =>
    have h := crit f legal.1.2.2.1
    change -3≤f-3-3 ∧ f-3-3≤ -1
    omega
  | firstDisable i l f =>
    have h := crit f legal.1.2.2.1
    change -3≤f-3-3 ∧ f-3-3≤ -1
    omega
  | repeatLoss i z f =>
    have h := crit f legal.1.2.1
    change -3≤f-3-3 ∧ f-3-3≤ -1
    omega
  | repeatDisable i z f =>
    have h := crit f legal.1.2.1
    change -3≤f-3-3 ∧ f-3-3≤ -1
    omega

theorem physical_bounds {u v : Vertex} {es : List Code} {count : Nat} {w : Int}
    (walk : PhysicalWalk I u es v count w) (src : u=sourceVertex)
    (dst : v=.terminal .loss) (one : count=1) : -3≤w ∧ w≤ -1 := by
  cases walk with
  | nil => simp [sourceVertex] at src dst; omega
  | @cons e es v count w legal tail =>
    have he := source_zero_impossible e legal src
    have hz : count=0 := by omega
    have endeq := zero_walk_disable_start I tail hz .loss (by decide) dst
    have stopped := physical_terminal_walk I tail .loss endeq
    have hw : w=0 := stopped.2.2.2
    have bounds := one_edge_bounds e legal he
    simpa only [hw,Int.add_zero] using bounds

theorem support_bounds (w : Int) (support : Support I .quotaLoss false start finish 1 w) :
    -3≤w ∧ w≤ -1 := by
  obtain ⟨es,walk⟩ := support
  exact physical_bounds walk decode_start decode_finish rfl

theorem regression_minimum : entries (minimum I .quotaLoss false 1) start finish=.finite (-3) := by
  have repr : Represents (.finite (-3)) (Support I .quotaLoss false start finish 1) :=
    ⟨support3,fun w hw => (support_bounds w hw).1⟩
  exact represents_unique _ _ _ (minimum_represents I .quotaLoss false 1 start finish) repr

theorem regression_maximum : entries (maximum I .quotaLoss false 1) start finish=.finite (-1) := by
  have repr := maximum_represents I .quotaLoss false 1 start finish
  cases value : entries (maximum I .quotaLoss false 1) start finish with
  | infinity => rw [value] at repr; exact False.elim (repr (-1) support5)
  | finite v =>
    rw [value] at repr
    have bound := (support_bounds v repr.1).2
    have other := repr.2 (-1) support5
    have eq : v= -1 := by omega
    exact congrArg Weight.finite eq

theorem mandatory_regression :
    Support I .quotaLoss false start finish 1 (-3) ∧
    Support I .quotaLoss false start finish 1 (-2) ∧
    Support I .quotaLoss false start finish 1 (-1) ∧
    entries (minimum I .quotaLoss false 1) start finish=.finite (-3) ∧
    entries (maximum I .quotaLoss false 1) start finish=.finite (-1) :=
  ⟨support3,support4,support5,regression_minimum,regression_maximum⟩

end Regression
end Bridge
end Ohlc
