import Ohlc.WeightedGraph

set_option autoImplicit false

namespace Ohlc
namespace Weighted

theorem source_valid (I : Instance) : vertexValid I sourceVertex := by
  exact ⟨Nat.zero_le _, trivial,I.start_below_entry⟩

theorem live_completed (l : Live) (c : Nat) : (l.control c).completed=c := by
  cases l <;> simp [Live.control,Control.completed]

theorem live_valid_iff (P : Params) (p : Int) (l : Live) (c : Nat) (R : Int) :
    ValidAt P p ⟨l.control c,R⟩ ↔ c<P.K ∧ l.valid P p := by
  cases l with
  | waiting => rfl
  | active h => simp only [Live.control,ValidAt,Live.valid]; omega

theorem physical_not_padding (I : Instance) (t : Terminal) :
    ¬ PhysicalEdge I (.padding t) := by
  intro h; exact h.1

theorem physical_source_not_terminal (I : Instance) (e : Code)
    (he : PhysicalEdge I e) (t : Terminal) : source I e ≠ .terminal t := by
  cases e <;> simp [source]
  exact False.elim he.1

def rank (I : Instance) : Vertex → Nat
  | .boundary i _ => 2*i
  | .postLoss i _ => 2*i+1
  | .terminal _ => 2*N I+1

theorem zero_code_rank (I : Instance) (e : Code) (hz : resource e=0) :
    rank I (source I e) < rank I (target I e) := by
  cases e <;> simp only [resource,source,target,rank] at * <;> omega

theorem walk_rank (I : Instance) (legal : Code → Prop)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : Walk I legal u es v c w) (hz : c=0) :
    u=v ∨ rank I u < rank I v := by
  induction walk with
  | nil => exact Or.inl rfl
  | @cons e es v c w edge tail ih =>
    have h0 : resource e=0 ∧ c=0 := by omega
    have first := zero_code_rank I e h0.1
    rcases ih h0.2 with he | hl
    · exact Or.inr (by simpa [he] using first)
    · exact Or.inr (Nat.lt_trans first hl)

theorem zero_nonempty_rank (I : Instance) (legal : Code → Prop)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : Walk I legal u es v c w) (hz : c=0) (nonempty : es≠[]) :
    rank I u < rank I v := by
  cases walk with
  | nil => contradiction
  | @cons e es v c w edge tail =>
    have h0 : resource e=0 ∧ c=0 := by omega
    have first := zero_code_rank I e h0.1
    rcases walk_rank I legal tail h0.2 with he | hl
    · simpa [he] using first
    · exact Nat.lt_trans first hl

/-- Applies to both the physical and padded graph: padding has resource one. -/
theorem zero_resource_acyclic (I : Instance) (legal : Code → Prop)
    {u : Vertex} {es : List Code} {w : Int}
    (walk : Walk I legal u es u 0 w) : es=[] := by
  by_cases he : es=[]
  · exact he
  · have h := zero_nonempty_rank I legal walk rfl he
    omega

theorem physical_terminal_walk (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) (t : Terminal) (hu : u=.terminal t) :
    es=[] ∧ v=.terminal t ∧ c=0 ∧ w=0 := by
  cases walk with
  | nil => exact ⟨rfl,hu,rfl,rfl⟩
  | @cons e es v c w edge tail =>
    exact False.elim ((physical_source_not_terminal I e edge t) hu)

theorem zero_edge_terminal_live (I : Instance) (e : Code)
    (hz : resource e=0) (t : Terminal) (ht : target I e=.terminal t) : t=.live := by
  cases e <;> simp_all [resource,target]

theorem zero_walk_disable_start (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) (hz : c=0)
    (t : Terminal) (ht : t≠.live) (hv : v=.terminal t) : u=.terminal t := by
  induction walk with
  | nil => exact hv
  | @cons e es v c w edge tail ih =>
    have h0 : resource e=0 ∧ c=0 := by omega
    have endeq := ih h0.2 hv
    exact False.elim (ht (zero_edge_terminal_live I e h0.1 t endeq))

theorem acceptance_live_prefix (P : Params) (component : Component) (c remaining : Nat)
    (accepted : accepts P component (c+remaining))
    (positive : component.terminal≠.live → 0<remaining) : c<P.K := by
  have hk := P.quota_pos
  cases component <;> simp only [accepts,Component.terminal] at *
  case markedLive => omega
  all_goals
    have hp := positive (by decide)
    omega

theorem accepted_walk_prefix_lt (I : Instance) (component : Component)
    {u : Vertex} {es : List Code} {remaining : Nat} {w : Int}
    (walk : PhysicalWalk I u es (.terminal component.terminal) remaining w)
    (nonterminal : ∀ t, u≠.terminal t) (completed : Nat)
    (accepted : accepts I.params component (completed+remaining)) :
    completed<I.params.K := by
  apply acceptance_live_prefix I.params component completed remaining accepted
  intro ht
  by_cases h : 0<remaining
  · exact h
  · have hz : remaining=0 := by omega
    have hu := zero_walk_disable_start I walk hz component.terminal ht rfl
    exact False.elim (nonterminal component.terminal hu)

theorem exit_terminal_nonloss (P : Params) (f : Int) :
    exitTerminal P f=.nonloss ↔ P.E+P.d≤f := by
  by_cases he : P.E+P.d≤f <;> simp [exitTerminal,he]

theorem exit_terminal_loss (P : Params) (f : Int) :
    exitTerminal P f=.loss ↔ f<P.E+P.d := by
  by_cases he : P.E+P.d≤f <;> simp [exitTerminal,he] <;> omega

theorem losing_exit_quota_exact (P : Params) (j : Nat) (f : Int)
    (loss : f-P.d<P.E) (quota : j≤P.K) :
    afterExit P j f=.disabled j ↔ j=P.K := by
  by_cases hj : j<P.K
  · simp [afterExit,loss,hj]; omega
  · have he : j=P.K := by omega
    simp [afterExit,loss,he]

theorem nonloss_exit_disables (P : Params) (j : Nat) (f : Int)
    (nonloss : P.E≤f-P.d) : afterExit P j f=.disabled j := by
  simp [afterExit,show ¬ f-P.d<P.E by omega]

def codePeaks : Code → List Int
  | .firstLoss _ _ f | .firstDisable _ _ f |
    .repeatLoss _ _ f | .repeatDisable _ _ f => [f]
  | _ => []

def walkPeaks (es : List Code) : List Int := es.flatMap codePeaks

theorem physical_resource_peak (I : Instance) (e : Code) (he : PhysicalEdge I e) :
    resource e=(codePeaks e).length := by
  cases e <;> simp [resource,codePeaks]
  exact False.elim he.1

theorem physical_walk_completed (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) : c=(walkPeaks es).length := by
  induction walk with
  | nil => rfl
  | @cons e es v c w edge tail ih =>
    simp only [walkPeaks,List.flatMap_cons,List.length_append]
    unfold walkPeaks at ih
    rw [← physical_resource_peak I e edge,← ih]

end Weighted
end Ohlc
