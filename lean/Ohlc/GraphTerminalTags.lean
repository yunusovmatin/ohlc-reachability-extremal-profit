import Ohlc.Lemma92

set_option autoImplicit false

namespace Ohlc
namespace Weighted

theorem peaks_prepend_last (e : Code) (es : List Code) (pre : List Int) (f : Int)
    (h : walkPeaks es=pre++[f]) :
    walkPeaks (e::es)=(codePeaks e++pre)++[f] := by
  change codePeaks e++walkPeaks es=(codePeaks e++pre)++[f]
  rw [h,List.append_assoc]

theorem disabled_terminal_last_peak (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w)
    (nonterminal : ∀ t, u≠.terminal t) (t : Terminal)
    (notLive : t≠.live) (last : v=.terminal t) :
    ∃ pre f, walkPeaks es=pre++[f] ∧ exitTerminal I.params f=t := by
  induction walk with
  | nil => exact False.elim (nonterminal t last)
  | @cons e es v c w edge tail ih =>
    have extend (hnt : ∀ k, target I e≠.terminal k) :
        ∃ pre f, walkPeaks (e::es)=pre++[f] ∧ exitTerminal I.params f=t := by
      obtain ⟨pre,f,hp,ht⟩ := ih hnt last
      exact ⟨codePeaks e++pre,f,peaks_prepend_last e es pre f hp,ht⟩
    cases e with
    | noStop i l => exact extend (by intro k hk; simp [target] at hk)
    | firstLoss i l f => exact extend (by intro k hk; simp [target] at hk)
    | repeatLoss i z f => exact extend (by intro k hk; simp [target] at hk)
    | finishWaiting i => exact extend (by intro k hk; simp [target] at hk)
    | finishActive i z h => exact extend (by intro k hk; simp [target] at hk)
    | firstDisable i l f =>
      have ht := physical_terminal_walk I tail (exitTerminal I.params f) rfl
      obtain ⟨rfl,hv,_,_⟩ := ht
      exact ⟨[],f,rfl,Vertex.terminal.inj (hv.symm.trans last)⟩
    | repeatDisable i z f =>
      have ht := physical_terminal_walk I tail (exitTerminal I.params f) rfl
      obtain ⟨rfl,hv,_,_⟩ := ht
      exact ⟨[],f,rfl,Vertex.terminal.inj (hv.symm.trans last)⟩
    | marking l =>
      have ht := physical_terminal_walk I tail .live rfl
      have eq : t=.live := (Vertex.terminal.inj (ht.2.1.symm.trans last)).symm
      exact False.elim (notLive eq)
    | padding t => exact False.elim edge.1

theorem accepted_disable_positive (I : Instance) (component : Component)
    (es : List Code) (c : Nat) (w : Int) (accepted : Accepted I component es c w)
    (disabled : component.terminal≠.live) : 0<c := by
  obtain ⟨pre,f,hp,ht⟩ := disabled_terminal_last_peak I accepted.1
    (by intro t h; contradiction) component.terminal disabled rfl
  have count := physical_walk_completed I accepted.1
  rw [hp,List.length_append] at count
  simp only [List.length_cons,List.length_nil] at count
  omega

theorem accepted_tagged_soundness (I : Instance) (component : Component)
    (gap : GaplessFrom I.first.O I.bars) (es : List Code) (c : Nat) (w : Int)
    (accepted : Accepted I component es c w) :
    ∃ e : DetailedExecution I,
      schedulePeaks I.params initial e.ticks=walkPeaks es ∧
      e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
      objective I.params component e.finalPrice e.terminal=w ∧
      (component.terminal≠.live →
        ∃ pre f, schedulePeaks I.params initial e.ticks=pre++[f] ∧
          exitTerminal I.params f=component.terminal) := by
  obtain ⟨e,hp,hc,hkind,hw⟩ := accepted_physical_soundness I component gap es c w accepted
  refine ⟨e,hp,hc,hkind,hw,?_⟩
  intro disabled
  obtain ⟨pre,f,last,tag⟩ := disabled_terminal_last_peak I accepted.1
    (by intro t h; contradiction) component.terminal disabled rfl
  exact ⟨pre,f,hp.trans last,tag⟩

theorem padded_physical_soundness (I : Instance) (component : Component)
    (gap : GaplessFrom I.first.O I.bars) (allowed : mayPad component=true)
    (es : List Code) (w : Int)
    (walk : PaddedWalk I component sourceVertex es (.terminal component.terminal)
      (budget I.params component) w) :
    ∃ c, ∃ e : DetailedExecution I, accepts I.params component c ∧
      c+paddingCount es=budget I.params component ∧
      schedulePeaks I.params initial e.ticks=walkPeaks es ∧
      e.terminal.control.completed=c ∧ terminalControl component.terminal c e.terminal.control ∧
      objective I.params component e.finalPrice e.terminal=w := by
  obtain ⟨c,physical,hc⟩ := padded_erasure I component walk
  have accepted : Accepted I component (stripPadding es) c w :=
    ⟨physical,(accepts_budget_iff I.params component allowed c).mpr (by omega)⟩
  obtain ⟨e,hp,count,kind,score⟩ := accepted_physical_soundness I component gap
    (stripPadding es) c w accepted
  exact ⟨c,e,accepted.2,hc.symm,
    hp.trans (padding_preserves_peak_list es),count,kind,score⟩

end Weighted
end Ohlc
