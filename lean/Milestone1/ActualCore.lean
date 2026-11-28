import Milestone1.MatrixCore

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

def width (I : Instance) (b : Nat) : Nat:=Storage.globalWidth I b

theorem width_linear (I : Instance) (b : Nat) : width I b+1≤81*combinedWidth I b := by
  have h:=Storage.global_width_linear I b
  have p:=count_log_positive I
  dsimp only [width,combinedWidth] at *
  omega

theorem envelope_data (I : Instance) (b : Nat) :
    natWidth (2*matrixEnvelope I b)+2≤width I b := by
  have envelope:=envelope_power_bound I b
  have doubled:=Nat.mul_le_mul_left 2 envelope
  have power : 2*2^(b+ceilLog2 (I.params.K+1)+2*countLog I+10)=
      2^(b+ceilLog2 (I.params.K+1)+2*countLog I+11):=by
    conv => rhs; rw [show b+ceilLog2 (I.params.K+1)+2*countLog I+11=
      (b+ceilLog2 (I.params.K+1)+2*countLog I+10)+1 by omega,Nat.pow_succ]
    ac_rfl
  rw [power] at doubled
  have w:=nat_width_at_power _ _ doubled
  dsimp only [width,Storage.globalWidth,combinedWidth]
  omega

theorem graph_address (I : Instance) (b : Nat) :
    natWidth (graphSize I)+1≤width I b := by
  have bound:=graph_size_width_power I
  have w:=nat_width_at_power _ _ (Nat.le_trans (by omega : graphSize I≤graphSize I+1) bound)
  dsimp only [width,Storage.globalWidth,combinedWidth]
  omega

theorem quota_fits (I : Instance) (b : Nat) : natWidth I.params.K≤width I b := by
  rw [quota_width]
  dsimp only [width,Storage.globalWidth,combinedWidth]
  omega

theorem labels_fit (I : Instance) (b : Nat) (C : Cache I)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (i : Fin vs.length) :
    natWidth (ranksWork I C vs).value[i.val]≤width I b := by
  subst vs
  have h:=rank_label_width I i
  have equal : (ranksWork I C (Bridge.vertices I)).value[i.val]=rank I (Bridge.decode I i) := by
    simp [ranks_work_value,Preparation.ranks,rank_agrees,Bridge.decode]
  rw [equal]
  dsimp only [width,Storage.globalWidth,combinedWidth]
  omega

theorem query_data (I : Instance) (b : Nat) (c : Component) (p : PreparedQuery I c) :
    natWidth (2*((I.params.K+1)*(p.vertices.length*(3*2^b)+3*2^b+
      p.vertices.length*(3*2^b))))+2≤width I b := by
  have small : p.vertices.length*(3*2^b)+3*2^b+p.vertices.length*(3*2^b)≤
      3*((p.vertices.length+1)*(3*2^b)) := by grind
  have scaled:=Nat.mul_le_mul_left (I.params.K+1) small
  rw [envelope_identity] at scaled
  have scaled' : (I.params.K+1)*(p.vertices.length*(3*2^b)+3*2^b+p.vertices.length*(3*2^b))≤matrixEnvelope I b:=by
    simpa only [matrixEnvelope,graphSize,←congrArg List.length p.agrees] using scaled
  have w:=nat_width_mono (Nat.mul_le_mul_left 2 scaled')
  exact Nat.le_trans (Nat.add_le_add_right w 2) (envelope_data I b)

/-- Matrix stage only. The input graph has already been prepared; neither its
    preparation time nor a whole-run address/allocation simulation is claimed. -/
theorem actual_core_counter (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) (neg : Bool) (t : Nat) (small : t≤I.params.K) :
    let p:=(queryPreparation I C c true neg).value
    (core (width I b) p.matrices.zero p.matrices.one p.labels p.start p.finish t).value=
      preparedScalar I c p t ∧
    (core (width I b) p.matrices.zero p.matrices.one p.labels p.start p.finish t).bitOperations≤
      100000*(p.vertices.length+1)^3*(binaryDepth t+1)*(width I b+1)^2 := by
  dsimp only
  let p:=(queryPreparation I C c true neg).value
  have matrices:=actual_query_adjacencies I b fit C c neg
  have address : natWidth p.vertices.length+1≤width I b:=by
    rw [congrArg List.length p.agrees]
    exact graph_address I b
  have ranks : ∀i : Fin p.vertices.length,natWidth p.labels[i.val]≤width I b:=by
    intro i
    exact labels_fit I b C (verticesWork I C).value (vertices_work_agree I C) i
  constructor
  · rw [core_value]
    simp only [coreWork,readWork,closure_work_value,resource_work_value,preparedScalar]
  · exact core_bound (width I b) I.params.K _ _ _ matrices.1 matrices.2
      (query_data I b c p) address (quota_fits I b) ranks _ _ t small

theorem actual_core_polynomial (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) (neg : Bool) (t : Nat) (small : t≤I.params.K) :
    let p:=(queryPreparation I C c true neg).value
    (core (width I b) p.matrices.zero p.matrices.one p.labels p.start p.finish t).bitOperations≤
      50000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
  let p:=(queryPreparation I C c true neg).value
  have coreBound:=(actual_core_counter I b fit C c neg t small).2
  have dim : p.vertices.length≤32*(N I+1)^2:=by
    rw [congrArg List.length p.agrees]
    simpa only [graphSize,Nat.pow_two] using Efficient.dimension_bound I
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have dimPlus : p.vertices.length+1≤33*(N I+1)^2:=by omega
  have cube:=Nat.pow_le_pow_left dimPlus 3
  have cubeEq : (33*(N I+1)^2)^3=35937*(N I+1)^6:=by
    rw [Nat.mul_pow,←Nat.pow_mul]
  rw [cubeEq] at cube
  have count:=binary_depth_mono small
  have positive:=quota_depth_positive I.params
  rw [←ceil_log2_quota] at count positive
  have depth : binaryDepth t+1≤2*ceilLog2 (I.params.K+1):=by omega
  have sq:=Nat.pow_le_pow_left (width_linear I b) 2
  rw [Nat.mul_pow] at sq
  have combined:=Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 100000 cube) depth) sq
  have normal : (100000*(35937*(N I+1)^6))*(2*ceilLog2 (I.params.K+1))*
      (81^2*(combinedWidth I b)^2)=
      (100000*35937*2*81^2)*((N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2):=by ac_rfl
  rw [normal] at combined
  have loosen:=Nat.mul_le_mul_right ((N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2)
    (show 100000*35937*2*81^2≤50000000000000 by decide)
  exact Nat.le_trans coreBound (Nat.le_trans combined (by simpa only [Nat.mul_assoc] using loosen))

end NumericalBit
end Ohlc
