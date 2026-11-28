import Ohlc.GraphFinite

set_option autoImplicit false

namespace Ohlc
namespace Weighted

theorem walk_append (I : Instance) (legal : Code → Prop)
    {u v t : Vertex} {es fs : List Code} {c d : Nat} {w r : Int}
    (a : Walk I legal u es v c w) (b : Walk I legal v fs t d r) :
    Walk I legal u (es++fs) t (c+d) (w+r) := by
  induction a with
  | nil => simpa using b
  | cons edge tail ih =>
    simpa only [List.cons_append,Nat.add_assoc,Int.add_assoc] using Walk.cons edge (ih b)

def stripPadding : List Code → List Code
  | [] => []
  | .padding _ :: es => stripPadding es
  | e :: es => e :: stripPadding es

def paddingCount : List Code → Nat
  | [] => 0
  | .padding _ :: es => 1+paddingCount es
  | _ :: es => paddingCount es

theorem strip_physical_cons (I : Instance) (e : Code) (es : List Code)
    (he : PhysicalEdge I e) : stripPadding (e::es)=e::stripPadding es := by
  cases e <;> try rfl
  exact False.elim he.1

theorem count_physical_cons (I : Instance) (e : Code) (es : List Code)
    (he : PhysicalEdge I e) : paddingCount (e::es)=paddingCount es := by
  cases e <;> try rfl
  exact False.elim he.1

/-- Erasure retains the exact physical code sequence and exactly its weight. -/
theorem padded_erasure (I : Instance) (component : Component)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PaddedWalk I component u es v c w) :
    ∃ physical,
      PhysicalWalk I u (stripPadding es) v physical w ∧
      c=physical+paddingCount es := by
  induction walk with
  | nil => exact ⟨0,.nil _,rfl⟩
  | @cons e es v c w edge tail ih =>
    obtain ⟨physical,hw,hcount⟩ := ih
    rcases edge with he | ⟨he,hpad⟩
    · refine ⟨resource e+physical,?_,?_⟩
      · rw [strip_physical_cons I e es he]
        exact .cons he hw
      · rw [count_physical_cons I e es he,hcount]
        omega
    · subst e
      have ht := physical_terminal_walk I hw component.terminal rfl
      have hv := ht.2.1
      have hc := ht.2.2.1
      have hw0 := ht.2.2.2
      refine ⟨physical,?_,?_⟩
      · simpa only [stripPadding,weight,Int.zero_add] using hw
      · simp only [resource,paddingCount]
        omega

theorem physical_lifts_to_padded (I : Instance) (component : Component)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) : PaddedWalk I component u es v c w := by
  induction walk with
  | nil => exact .nil _
  | cons edge tail ih => exact .cons (Or.inl edge) ih

theorem padding_walk (I : Instance) (component : Component) (count : Nat)
    (allowed : mayPad component=true) :
    PaddedWalk I component (.terminal component.terminal)
      (List.replicate count (.padding component.terminal))
      (.terminal component.terminal) count 0 := by
  induction count with
  | zero => exact .nil _
  | succ n ih =>
    have step : PaddedEdge I component (.padding component.terminal) :=
      Or.inr ⟨rfl,allowed⟩
    simpa only [List.replicate_succ,resource,weight,Int.zero_add,Nat.add_comm 1 n] using
      Walk.cons step ih

theorem budget_padding_construction (I : Instance) (component : Component)
    {u : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es (.terminal component.terminal) c w)
    (allowed : mayPad component=true) (within : c≤budget I.params component) :
    PaddedWalk I component u
      (es++List.replicate (budget I.params component-c) (.padding component.terminal))
      (.terminal component.terminal) (budget I.params component) w := by
  have a := physical_lifts_to_padded I component walk
  have b := padding_walk I component (budget I.params component-c) allowed
  have both := walk_append I (PaddedEdge I component) a b
  have hc : c+(budget I.params component-c)=budget I.params component := by omega
  simpa only [hc,Int.add_zero] using both

theorem no_padding_exact_components (I : Instance) (component : Component)
    (notAllowed : mayPad component=false) (e : Code) :
    PaddedEdge I component e ↔ PhysicalEdge I e := by
  constructor
  · intro h
    rcases h with h | ⟨_,hp⟩
    · exact h
    · rw [notAllowed] at hp
      contradiction
  · exact Or.inl

theorem accepts_budget_iff (P : Params) (component : Component)
    (allowed : mayPad component=true) (c : Nat) :
    accepts P component c ↔ c≤budget P component := by
  cases component <;> simp_all [mayPad,accepts,budget]

/-- Exact resource after optional padding is equivalent to the original budget row. -/
theorem padded_budget_equivalence (I : Instance) (component : Component)
    (allowed : mayPad component=true) (w : Int) :
    (∃ es, PaddedWalk I component sourceVertex es (.terminal component.terminal)
      (budget I.params component) w) ↔
    (∃ es c, Accepted I component es c w) := by
  constructor
  · intro h
    obtain ⟨es,walk⟩ := h
    obtain ⟨c,physical,hc⟩ := padded_erasure I component walk
    have bound : c≤budget I.params component := by omega
    exact ⟨stripPadding es,c,physical,(accepts_budget_iff I.params component allowed c).mpr bound⟩
  · intro h
    obtain ⟨es,c,walk,accepted⟩ := h
    exact ⟨_,budget_padding_construction I component walk allowed
      ((accepts_budget_iff I.params component allowed c).mp accepted)⟩

theorem padding_preserves_peak_list (es : List Code) :
    walkPeaks (stripPadding es)=walkPeaks es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [stripPadding,walkPeaks,List.flatMap_cons,codePeaks,List.nil_append] at *
    all_goals rw [ih]

def paddedCandidates (I : Instance) (component : Component) : List Code :=
  edgeCandidates I ++ if mayPad component then [.padding component.terminal] else []

theorem padded_edge_finite (I : Instance) (component : Component) (e : Code)
    (edge : PaddedEdge I component e) : e∈paddedCandidates I component := by
  rcases edge with physical | ⟨eq,allowed⟩
  · exact List.mem_append_left _ (physical_edge_finite I e physical)
  · subst e
    apply List.mem_append_right
    simp [allowed]

theorem padded_cubic_bound (I : Instance) (component : Component) :
    (paddedCandidates I component).length ≤
      1400*((N I+1)*((N I+1)*(N I+1)))+1 := by
  have h := edge_cubic_bound I
  unfold paddedCandidates
  by_cases hp : mayPad component=true
  · simp only [hp,ite_true,List.length_append,List.length_cons,List.length_nil]
    omega
  · have hf : mayPad component=false := by cases hc : mayPad component <;> simp_all
    simp only [hf,Bool.false_eq_true,if_false,List.length_append,List.length_nil,Nat.add_zero]
    omega

end Weighted
end Ohlc
