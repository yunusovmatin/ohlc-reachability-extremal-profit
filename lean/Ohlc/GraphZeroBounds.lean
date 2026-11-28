import Ohlc.GraphTerminalTags

set_option autoImplicit false

namespace Ohlc
namespace Algorithm

open Weighted

theorem vertex_rank_bound (I : Instance) (v : Vertex) (valid : vertexValid I v) :
    rank I v≤2*N I+1 := by
  cases v with
  | boundary i l =>
    have hi := valid.1
    simp only [rank]; omega
  | postLoss i z => change i<N I at valid; simp only [rank]; omega
  | terminal t => exact Nat.le_refl _

theorem zero_walk_rank_length (I : Instance) (legal : Code → Prop)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : Walk I legal u es v c w) (zero : c=0) :
    rank I u+es.length≤rank I v := by
  induction walk with
  | nil => simp
  | @cons e es v c w edge tail ih =>
    have hz : resource e=0 ∧ c=0 := by omega
    have first := zero_code_rank I e hz.1
    have rest := ih hz.2
    simp only [List.length_cons]
    omega

theorem padded_target_valid (I : Instance) (component : Component) (e : Code)
    (edge : PaddedEdge I component e) : vertexValid I (target I e) := by
  rcases edge with physical | ⟨rfl,allowed⟩
  · exact physical.2.2
  · trivial

theorem padded_walk_target_valid (I : Instance) (component : Component)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PaddedWalk I component u es v c w) (valid : vertexValid I u) :
    vertexValid I v := by
  induction walk with
  | nil => exact valid
  | cons edge tail ih => exact ih (padded_target_valid I component _ edge)

/-- Concrete bound for the preserved OHLC graph, including optional padding. -/
theorem zero_graph_walk_length (I : Instance) (component : Component)
    {u v : Vertex} {es : List Code} {w : Int}
    (walk : PaddedWalk I component u es v 0 w) (valid : vertexValid I u) :
    es.length≤2*N I+1 := by
  have length := zero_walk_rank_length I (PaddedEdge I component) walk rfl
  have last := vertex_rank_bound I v (padded_walk_target_valid I component walk valid)
  omega

end Algorithm
end Ohlc
