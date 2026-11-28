import Ohlc.OutputBoundary

set_option autoImplicit false
namespace Ohlc
namespace Efficient
open Tropical Weighted

theorem unique_length {α : Type} [DecidableEq α] (xs : List α) :
    (Bridge.unique xs).length≤xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [Bridge.unique,List.length_cons]
    split
    · omega
    · simp only [List.length_cons]; omega

theorem dimension_bound (I : Instance) : (Bridge.vertices I).length≤32*((N I+1)*(N I+1)) := by
  have dedup := unique_length ((vertexCandidates I).filter (fun v => decide (vertexValid I v)))
  have filtered := List.length_filter_le (fun v => decide (vertexValid I v)) (vertexCandidates I)
  have original := vertex_quadratic_bound I
  exact Nat.le_trans dedup (Nat.le_trans filtered original)

theorem cube_mono {a b : Nat} (h : a≤b) : a*(a*a)≤b*(b*b) :=
  Nat.mul_le_mul h (Nat.mul_le_mul h h)

theorem actual_closure_arithmetic (I : Instance) (c : Component) (pad neg : Bool) :
    closureCost (tabulate (Bridge.adjacency I c pad neg 0))
      (fun i => rank I (Bridge.decode I i)) ≤
    5*((32*((N I+1)*(N I+1)))*
      ((32*((N I+1)*(N I+1)))*(32*((N I+1)*(N I+1))))) :=
  Nat.le_trans (closure_cost_cubic _ _) (Nat.mul_le_mul_left _ (cube_mono (dimension_bound I)))

/-- This is the preserved dense adjacency definition's candidate-visit count only.
    It is NOT the completed whole-algorithm arithmetic cost. -/
def adjacencyVisits (I : Instance) (c : Component) : Nat :=
  (Bridge.vertices I).length*((Bridge.vertices I).length*(paddedCandidates I c).length)

theorem adjacency_visit_bound (I : Instance) (c : Component) :
    adjacencyVisits I c ≤
      (32*((N I+1)*(N I+1)))*((32*((N I+1)*(N I+1)))*
        (1400*((N I+1)*((N I+1)*(N I+1)))+1)) :=
  Nat.mul_le_mul (dimension_bound I) (Nat.mul_le_mul (dimension_bound I) (padded_cubic_bound I c))

end Efficient
end Ohlc
