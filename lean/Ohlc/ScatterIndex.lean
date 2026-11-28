import Ohlc.ArithmeticStatus

set_option autoImplicit false
namespace Ohlc
namespace Scatter
open Weighted Tropical

/-- Tail is evaluated once and shared, unlike an unshared recursive expression. -/
def uniqueFast {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x::xs =>
    let tail := uniqueFast xs
    if x∈tail then tail else x::tail

theorem unique_fast_agrees {α : Type} [DecidableEq α] (xs : List α) : uniqueFast xs=Bridge.unique xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [uniqueFast,Bridge.unique,ih]

def vertices (I : Instance) : List Vertex :=
  uniqueFast ((vertexCandidates I).filter (fun v => decide (vertexValid I v)))

theorem vertices_agree (I : Instance) : vertices I=Bridge.vertices I := unique_fast_agrees _

/-- The explicit list is a cached runtime input; the agreement proof is erased. -/
def lookup (I : Instance) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (v : Vertex) (valid : vertexValid I v) : Fin vs.length :=
  Bridge.locate vs v (by rw [agree]; exact (Bridge.vertex_mem I v).mpr valid)

theorem lookup_value (I : Instance) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (v : Vertex) (valid : vertexValid I v) : vs[lookup I vs agree v valid]=v := Bridge.locate_value ..

theorem lookup_canonical (I : Instance) (v : Vertex) (valid : vertexValid I v) :
    lookup I (Bridge.vertices I) rfl v valid=Bridge.encode I v valid := rfl

def ranks (I : Instance) (vs : List Vertex) : Vector Nat vs.length :=
  Vector.ofFn (fun i => rank I vs[i])

theorem rank_value (I : Instance) (vs : List Vertex) (i : Fin vs.length) :
    (ranks I vs)[i]=rank I vs[i] := by simp [ranks]

end Scatter
end Ohlc
