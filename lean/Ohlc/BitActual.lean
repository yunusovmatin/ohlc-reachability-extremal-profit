import Ohlc.BitPower

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total Preparation Arithmetic

theorem prepared_matrices_bounded (I : Instance) (b : Nat) (h : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    MatrixBound (3*(2^b)) (prepareWork I C c pad neg vs agree).value.zero ∧
    MatrixBound (3*(2^b)) (prepareWork I C c pad neg vs agree).value.one := by
  subst vs
  rw [prepare_work_value,Preparation.prepare_agrees]
  constructor
  · intro i j
    have eq := congrFun (congrFun (Scatter.prepare_canonical I c pad neg 0) i) j
    have bound := zero_and_unit_adjacency_bounded I b h c pad neg 0 i j
    rw [entries_tabulate] at bound
    simpa only [Scatter.atResource,if_true] using eq.symm ▸ bound
  · intro i j
    have eq := congrFun (congrFun (Scatter.prepare_canonical I c pad neg 1) i) j
    have bound := zero_and_unit_adjacency_bounded I b h c pad neg 1 i j
    rw [entries_tabulate] at bound
    simpa only [Scatter.atResource,if_false] using eq.symm ▸ bound

theorem actual_query_adjacencies (I : Instance) (b : Nat) (h : InputFits I b) (C : Cache I)
    (c : Component) (neg : Bool) :
    let q := (queryPreparation I C c true neg).value
    MatrixBound (3*(2^b)) q.matrices.zero ∧ MatrixBound (3*(2^b)) q.matrices.one :=
  prepared_matrices_bounded I b h C c true neg (verticesWork I C).value (vertices_work_agree I C)

def graphSize (I : Instance) : Nat := (Bridge.vertices I).length
def matrixEnvelope (I : Instance) (b : Nat) : Nat :=
  (I.params.K+1)*((graphSize I+1)*(9*(2^b)))

theorem elementary_envelope (n K m : Nat) :
    n*m+K*(n*m+m+n*m)≤(K+1)*(3*((n+1)*m)) := by
  have one := Nat.mul_le_mul_right m (show n≤3*(n+1) by omega)
  have two := Nat.mul_le_mul_right m (show n+1+n≤3*(n+1) by omega)
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at one two
  have scaled := Nat.mul_le_mul_left K two
  have combined := Nat.add_le_add one scaled
  simp only [Nat.add_mul,Nat.one_mul] at ⊢
  omega

theorem envelope_identity (n K b : Nat) :
    (K+1)*(3*((n+1)*(3*(2^b))))=(K+1)*((n+1)*(9*(2^b))) := by
  congr 1
  calc
    3*((n+1)*(3*(2^b)))=(n+1)*((3*3)*(2^b)) := by ac_rfl
    _=_ := rfl

theorem scalar_from_adjacencies (I : Instance) (b : Nat) (c : Component) (q : PreparedQuery I c)
    (adj : MatrixBound (3*(2^b)) q.matrices.zero ∧ MatrixBound (3*(2^b)) q.matrices.one)
    (t : Nat) (quota : t≤I.params.K) : Bounded (matrixEnvelope I b) (scalarWork I c q t).value := by
  let m := 3*(2^b)
  have zero := closure_bounded q.matrices.zero q.labels adj.1
  have power := resource_result_bounded (closureWork q.matrices.zero q.labels).value q.matrices.one zero adj.2 t
  have elem := elementary_envelope q.vertices.length I.params.K m
  have grow := Nat.mul_le_mul_right (q.vertices.length*m+m+q.vertices.length*m) quota
  have limit : q.vertices.length*m+t*(q.vertices.length*m+m+q.vertices.length*m)≤matrixEnvelope I b := by
    have agree : q.vertices.length=graphSize I := congrArg List.length q.agrees
    dsimp only [m] at elem grow
    rw [envelope_identity] at elem
    rw [agree] at elem
    rw [agree] at grow ⊢
    dsimp only [matrixEnvelope]
    dsimp only [m]
    omega
  have result := matrix_bound_mono limit power
  simp only [Total.scalarWork,sized_work_eq,coreWork,readWork]
  exact result q.start q.finish

theorem actual_scalar_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (C : Cache I)
    (c : Component) (neg : Bool) (t : Nat) (quota : t≤I.params.K) :
    Bounded (matrixEnvelope I b) (scalarWork I c (queryPreparation I C c true neg).value t).value :=
  scalar_from_adjacencies I b c (queryPreparation I C c true neg).value
    (actual_query_adjacencies I b h C c neg) t quota

theorem actual_query_magnitude (I : Instance) (b : Nat) (h : InputFits I b) (C : Cache I)
    (c : Component) (neg : Bool) : Bounded (matrixEnvelope I b) (queryWork I C c neg).value := by
  have scalar := actual_scalar_magnitude I b h C c neg (budgetWork I.params c).value
    (by rw [budget_work_value]; exact budget_le_quota I.params c)
  dsimp only [queryWork]
  cases neg
  · exact scalar
  · exact negate_bounded scalar

theorem actual_output_magnitudes (I : Instance) (b : Nat) (h : InputFits I b) :
    Bounded (matrixEnvelope I b) (evaluateWork I).value.markedLo ∧
    Bounded (matrixEnvelope I b) (evaluateWork I).value.markedHi ∧
    Bounded (matrixEnvelope I b) (evaluateWork I).value.quotaLo ∧
    Bounded (matrixEnvelope I b) (evaluateWork I).value.quotaHi := by
  let C := (buildCache I).value
  have a := actual_query_magnitude I b h C .markedLive false
  have c := actual_query_magnitude I b h C .markedNonloss false
  have d := actual_query_magnitude I b h C .markedLoss false
  have e := actual_query_magnitude I b h C .markedLive true
  have f := actual_query_magnitude I b h C .markedNonloss true
  have g := actual_query_magnitude I b h C .markedLoss true
  have u := actual_query_magnitude I b h C .quotaNonloss false
  have v := actual_query_magnitude I b h C .quotaLoss false
  have x := actual_query_magnitude I b h C .quotaNonloss true
  have y := actual_query_magnitude I b h C .quotaLoss true
  exact ⟨choose_bounded a (choose_bounded c d),max_bounded e (max_bounded f g),
    choose_bounded u v,max_bounded x y⟩

end Bit
end Ohlc
