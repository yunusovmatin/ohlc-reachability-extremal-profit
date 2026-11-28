import Ohlc.EfficientMatrices

set_option autoImplicit false
namespace Ohlc
namespace Output
open Weighted Tropical

def ComponentSupport (I : Instance) (c : Component) (w : Int) : Prop :=
  ∃ es count, Accepted I c es count w

def componentMinimum (I : Instance) (c : Component) : Weight :=
  entries (Efficient.minimum I c true (budget I.params c)) (Bridge.sourceIndex I) (Bridge.terminalIndex I c)
def componentMaximum (I : Instance) (c : Component) : Weight :=
  entries (Efficient.maximum I c true (budget I.params c)) (Bridge.sourceIndex I) (Bridge.terminalIndex I c)

theorem exact_component_acceptance (P : Params) (c : Component) (no : mayPad c=false) (t : Nat) :
    accepts P c t ↔ t=budget P c := by cases c <;> simp_all [mayPad,accepts,budget]

theorem query_support (I : Instance) (c : Component) (w : Int) :
    Bridge.Support I c true (Bridge.sourceIndex I) (Bridge.terminalIndex I c) (budget I.params c) w ↔
    ComponentSupport I c w := by
  change (∃ es, PaddedWalk I c (Bridge.decode I (Bridge.sourceIndex I)) es
    (Bridge.decode I (Bridge.terminalIndex I c)) (budget I.params c) w) ↔ _
  rw [Bridge.decode_source_index,Bridge.decode_terminal_index]
  by_cases allowed : mayPad c=true
  · exact padded_budget_equivalence I c allowed w
  · have no : mayPad c=false := by cases h : mayPad c <;> simp_all
    have equal : PaddedEdge I c=PhysicalEdge I := by
      funext e; exact propext (no_padding_exact_components I c no e)
    constructor
    · rintro ⟨es,walk⟩
      change Walk I (PaddedEdge I c) _ _ _ _ _ at walk
      rw [equal] at walk
      exact ⟨es,budget I.params c,walk,(exact_component_acceptance I.params c no _).mpr rfl⟩
    · rintro ⟨es,count,walk,accepted⟩
      have eq := (exact_component_acceptance I.params c no count).mp accepted
      subst count
      exact ⟨es,physical_lifts_to_padded I c walk⟩

theorem component_minimum_correct (I : Instance) (c : Component) :
    Represents (componentMinimum I c) (ComponentSupport I c) := by
  have h := (Efficient.efficient_bridge I c true (budget I.params c)
    (Bridge.sourceIndex I) (Bridge.terminalIndex I c)).1
  exact represents_congr _ _ _ (query_support I c) h

theorem maximum_congr (a : Weight) (P Q : Int → Prop) (equal : ∀ w, P w ↔ Q w)
    (repr : RepresentsMaximum a P) : RepresentsMaximum a Q := by
  cases a with
  | infinity => exact fun w hw => repr w ((equal w).mpr hw)
  | finite v => exact ⟨(equal v).mp repr.1,fun w hw => repr.2 w ((equal w).mpr hw)⟩

theorem component_maximum_correct (I : Instance) (c : Component) :
    RepresentsMaximum (componentMaximum I c) (ComponentSupport I c) := by
  have h := (Efficient.efficient_bridge I c true (budget I.params c)
    (Bridge.sourceIndex I) (Bridge.terminalIndex I c)).2.1
  exact maximum_congr _ _ _ (query_support I c) h

theorem all_five_acceptance_rows (P : Params) :
    budget P .markedLive=P.K-1 ∧ mayPad .markedLive=true ∧
    budget P .markedNonloss=P.K ∧ mayPad .markedNonloss=true ∧
    budget P .markedLoss=P.K ∧ mayPad .markedLoss=false ∧
    budget P .quotaNonloss=P.K ∧ mayPad .quotaNonloss=false ∧
    budget P .quotaLoss=P.K ∧ mayPad .quotaLoss=false := by simp [budget,mayPad]

end Output
end Ohlc
