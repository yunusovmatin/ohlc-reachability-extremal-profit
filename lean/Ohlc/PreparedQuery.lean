import Ohlc.MeasuredRanks

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

structure PreparedQuery (I : Instance) (c : Component) where
  vertices : List Vertex
  agrees : vertices=Bridge.vertices I
  matrices : Scatter.Matrices vertices.length
  labels : Vector Nat vertices.length
  start : Fin vertices.length
  finish : Fin vertices.length

def queryPreparation (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool) :
    Work (PreparedQuery I c) :=
  let vs := verticesWork I C
  let agree := vertices_work_agree I C
  let matrices := prepareWork I C c pad neg vs.value agree
  let labels := ranksWork I C vs.value
  let start := lookupWork vs.value sourceVertex (by
    rw [agree]; exact (Bridge.vertex_mem I _).mpr (source_valid I))
  let finish := lookupWork vs.value (.terminal c.terminal) (by
    rw [agree]; exact (Bridge.vertex_mem I _).mpr trivial)
  ⟨⟨vs.value,agree,matrices.value,labels.value,start.value,finish.value⟩,
    vs.charge+matrices.charge+labels.charge+start.charge+finish.charge+6⟩

def preparedScalar (I : Instance) (c : Component) (q : PreparedQuery I c) (t : Nat) : Weight :=
  let Z := Efficient.closure q.matrices.zero (fun i => q.labels[i])
  let D := exactResourceMinimum Z q.matrices.one t
  entries D q.start q.finish

theorem query_preparation_scalar (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool) (t : Nat) :
    preparedScalar I c (queryPreparation I C c pad neg).value t=
      Preparation.scalar I C c pad neg (verticesWork I C).value (vertices_work_agree I C) t := by
  simp only [preparedScalar,queryPreparation,prepare_work_value,ranks_work_value,
    lookup_work_value,Preparation.scalar,Preparation.matrix,Scatter.lookup]

theorem query_preparation_charge (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool) :
    (queryPreparation I C c pad neg).charge≤3000000*(N I+1)^5 := by
  let vs := (verticesWork I C).value
  have agree : vs=Bridge.vertices I := vertices_work_agree I C
  have gen := vertices_work_polynomial I C
  have graph := prepare_work_polynomial I C c pad neg vs agree
  have labels := ranks_work_charge I C vs
  have start := Scatter.lookup_charge_bound sourceVertex vs
  have finish := Scatter.lookup_charge_bound (.terminal c.terminal) vs
  let A := N I+1
  have pos : 0<A := by dsimp [A]; omega
  have one5 : 1≤A^5 := Nat.one_le_pow _ _ pos
  have v : vs.length≤32*A^2 := by
    rw [agree]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,A] using Efficient.dimension_bound I
  have sq := Nat.mul_le_mul v v
  rw [monomial_product 2 2 32 32 A] at sq
  simp only [Nat.reduceMul,Nat.reduceAdd] at sq
  have g5 := raise_degree pos 20000 4 5 (by decide)
  have q5 := raise_degree pos 3072 4 5 (by decide)
  have v5 := raise_degree pos 896 2 5 (by decide)
  dsimp only [queryPreparation]
  rw [lookup_work_charge,lookup_work_charge]
  change (verticesWork I C).charge+(prepareWork I C c pad neg vs agree).charge+
    (ranksWork I C vs).charge+Scatter.lookupCharge sourceVertex vs+
      Scatter.lookupCharge (.terminal c.terminal) vs+6≤3000000*A^5
  change (verticesWork I C).charge≤20000*A^4 at gen
  change (prepareWork I C c pad neg vs agree).charge≤2000000*A^5 at graph
  omega

end Arithmetic
end Ohlc
