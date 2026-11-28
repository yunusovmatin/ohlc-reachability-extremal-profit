import Ohlc.CandidatePlan
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def reference (I : Instance) (c : Component) : List Code := sequence (N I) I.critical c

theorem reference_bits (I : Instance) (C : Cache I) (c : Component) :
    reference I c=(candidatesBits I C c).value := by
  rw [←sequence_reference,C.size_eq,C.critical_eq]
  rfl

theorem reference_length (I : Instance) (c : Component) :
    (reference I c).length=totalSize (N I) I.critical.length c := sequence_length _ _ _

theorem reference_get (I : Instance) (c : Component) (j : Nat)
    (bound : j<totalSize (N I) I.critical.length c) :
    (reference I c)[j]?=some (ordinal (N I) I.critical c j) := ordinal_get _ _ _ _ bound

theorem reference_all_fits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    ∀e∈reference I c,CodeFits (globalWidth I b) e := by
  intro e mem
  have m : e∈(candidatesWork I (buildCache I).value c).value := by
    rw [←candidates_bits_value,←reference_bits I (buildCache I).value c]
    exact mem
  exact generated_code_fits I b fit e (measured_candidate_fields I (buildCache I).value c e m)

theorem read_ordinal_exact (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (c : Component) (ae : a=layout (N I) I.critical.length c) (j : Nat) :
    (storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c j).value=
      ordinal (N I) I.critical c j := by
  rw [ae,rep.2.2.2]
  exact stored_ordinal_value H (global_large I b) _ _ rep.2.2.1 _ c j

theorem read_ordinal_get (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (c : Component) (ae : a=layout (N I) I.critical.length c) (j : Nat) (bound : j<a.total) :
    (reference I c)[j]?=some (storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c j).value := by
  rw [read_ordinal_exact I b H ctx rep a c ae j]
  have bd : j<totalSize (N I) I.critical.length c := by simpa only [ae,layout] using bound
  exact reference_get I c j bd

theorem read_ordinal_fits (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (c : Component) (ae : a=layout (N I) I.critical.length c) (j : Nat) (bound : j<a.total) :
    CodeFits (globalWidth I b) (storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c j).value :=
  reference_all_fits I b fit c _ (List.mem_of_getElem? (read_ordinal_get I b H ctx rep a c ae j bound))

theorem stored_layout_small (I : Instance) (b : Nat) (c : Component) (a : Layout)
    (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b)) : LayoutSmall (globalWidth I b) a := by
  rw [ae] at small ⊢
  exact layout_small _ _ _ (by simp [N,Instance.bars]) small

attribute [irreducible] reference

end CandidateArena
end Ohlc
