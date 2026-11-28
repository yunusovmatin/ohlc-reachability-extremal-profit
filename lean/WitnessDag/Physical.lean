import WitnessDag.Attainment
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
namespace Ohlc.Witness
open Tropical Weighted Efficient

theorem physical_padding_zero (I : Instance) {u v : Vertex} {es : List Code} {count : Nat} {w : Int}
 (walk : PhysicalWalk I u es v count w) : paddingCount es=0 := by
 induction walk with
 | nil=>rfl
 | @cons e es v count w legal tail ih=>rw [count_physical_cons I e es legal,ih]

theorem erase_to_accepted (I : Instance) (c : Component) (es : List Code) (profit : Int)
 (walk : PaddedWalk I c sourceVertex es (.terminal c.terminal) (budget I.params c) profit) :
 ∃completed,Accepted I c (stripPadding es) completed profit ∧ budget I.params c=completed+paddingCount es := by
 obtain ⟨completed,physical,total⟩:=padded_erasure I c walk
 have accepted : accepts I.params c completed:=by
  by_cases allowed : mayPad c=true
  · exact (accepts_budget_iff I.params c allowed completed).mpr (by omega)
  · have no : mayPad c=false:=by cases h : mayPad c <;> simp_all
    have equal : PaddedEdge I c=PhysicalEdge I:=by
     funext code;exact propext (no_padding_exact_components I c no code)
    have raw : PhysicalWalk I sourceVertex es (.terminal c.terminal) (budget I.params c) profit:=by
     change Walk I (PaddedEdge I c) _ _ _ _ _ at walk
     rw [equal] at walk
     exact walk
    have zero:=physical_padding_zero I raw
    have eq : completed=budget I.params c:=by rw [zero] at total;omega
    exact (Output.exact_component_acceptance I.params c no completed).mpr eq
 exact ⟨completed,⟨physical,accepted⟩,total⟩

theorem component_physical_witness (I : Instance) (c : Component) (neg : Bool) (profit : Int)
 (gap : GaplessFrom I.first.O I.bars) (finite : TenStore.componentValue I c neg=.finite profit) :
 ∃r node es completed, ∃execution : DetailedExecution I,
  (query I c true neg (budget I.params c)).pool.lookup r=some node ∧
  node.count=budget I.params c ∧ node.gain=Bridge.sign neg profit ∧
  expand (query I c true neg (budget I.params c)).pool.lookup (refPriority I r) r=some es ∧
  Accepted I c (stripPadding es) completed profit ∧ budget I.params c=completed+paddingCount es ∧
  schedulePeaks I.params initial execution.ticks=walkPeaks es ∧
  execution.terminal.control.completed=completed ∧ terminalControl c.terminal completed execution.terminal.control ∧
  objective I.params c execution.finalPrice execution.terminal=profit ∧
  (c.terminal≠.live → ∃pre f,schedulePeaks I.params initial execution.ticks=pre++[f] ∧ exitTerminal I.params f=c.terminal) := by
 obtain ⟨r,node,es,found,count,gain,decoded,walk⟩:=component_attaining_decode I c neg profit finite
 obtain ⟨completed,accepted,total⟩:=erase_to_accepted I c es profit walk
 obtain ⟨execution,peaks,done,kind,score,last⟩:=accepted_tagged_soundness I c gap (stripPadding es) completed profit accepted
 exact ⟨r,node,es,completed,execution,found,count,gain,decoded,accepted,total,
  peaks.trans (padding_preserves_peak_list es),done,kind,score,last⟩

theorem component_no_root (I : Instance) (c : Component) (neg : Bool) :
 TenStore.componentValue I c neg=.infinity ↔
 (query I c true neg (budget I.params c)).roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I c]=none := by
 rw [←component_reference]
 have inf :=roots_infinite (query I c true neg (budget I.params c)).roots (Bridge.sourceIndex I) (Bridge.terminalIndex I c)
 change ((if neg then negate (componentRaw I c neg) else componentRaw I c neg)=.infinity) ↔ _
 have normalized : (if neg then negate (componentRaw I c neg) else componentRaw I c neg)=.infinity ↔ componentRaw I c neg=.infinity:=by
  cases neg with
  | false=>rfl
  | true=>cases componentRaw I c true <;> simp [negate]
 exact normalized.trans inf

theorem unreachable_quota_no_execution (I : Instance) (b : Nat) (fit : Bit.InputFits I b)
 (gap : GaplessFrom I.first.O I.bars) (absent : (TenStore.evaluate I b fit).value.quotaEmpty=true) :
 ¬∃w,ControllerQuota I w :=
 (TenStore.controller_output_correct I b fit gap).2.2.2.2.mp absent
end Ohlc.Witness
