import Ohlc.BitCost

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total Preparation Arithmetic

def stageEnvelope (n K m : Nat) : Nat := (K+1)*(3*((n+1)*m))

def StagesBound {n : Nat} (m K : Nat) (A U : Dense n) (labels : Vector Nat n) : Prop :=
  let E := stageEnvelope n K m
  let Z := (closureWork A labels).value
  let left := (productWork Z U).value
  let block := (productWork left Z).value
  MatrixBound E A ∧ MatrixBound E U ∧ MatrixBound E Z ∧ MatrixBound E left ∧ MatrixBound E block ∧
  (∀pre post,(sortWork labels (finWork n).value).value=pre++post →
    MatrixBound E (processWork A pre (emptyWork n).value).value) ∧
  (∀s,s≤K →
    MatrixBound E (binaryWork block s).value ∧
    MatrixBound E (binaryWork block (s/2)).value ∧
    MatrixBound E (productWork (binaryWork block (s/2)).value (binaryWork block (s/2)).value).value ∧
    (s%2=1 → MatrixBound E
      (productWork (productWork (binaryWork block (s/2)).value (binaryWork block (s/2)).value).value block).value))

theorem all_matrix_stages_bounded {n m : Nat} (A U : Dense n) (labels : Vector Nat n)
    (ha : MatrixBound m A) (hu : MatrixBound m U) (K : Nat) : StagesBound m K A U labels := by
  let B := 3*((n+1)*m)
  have mb : m≤B := by
    have h := Nat.mul_le_mul_right m (show 1≤3*(n+1) by omega)
    simpa only [Nat.one_mul,Nat.mul_assoc] using h
  have zb : n*m≤B := by
    have h := Nat.mul_le_mul_right m (show n≤3*(n+1) by omega)
    simpa only [Nat.mul_assoc] using h
  have bb : n*m+m+n*m≤B := by
    have h := Nat.mul_le_mul_right m (show n+1+n≤3*(n+1) by omega)
    dsimp only [B]
    simpa only [Nat.mul_assoc,Nat.add_mul,Nat.one_mul] using h
  have be : B≤stageEnvelope n K m := by
    have h := Nat.mul_le_mul_right B (show 1≤K+1 by omega)
    simpa only [Nat.one_mul,stageEnvelope,B] using h
  have ze : n*m≤stageEnvelope n K m := Nat.le_trans zb be
  have le : n*m+m≤stageEnvelope n K m := Nat.le_trans (by omega : n*m+m≤B) be
  have z := closure_bounded A labels ha
  have l := product_bounded (closureWork A labels).value U z hu
  have block := product_bounded (productWork (closureWork A labels).value U).value (closureWork A labels).value l z
  have scale := Nat.mul_le_mul_left (K+1) bb
  change (K+1)*(n*m+m+n*m)≤stageEnvelope n K m at scale
  refine ⟨matrix_bound_mono (Nat.le_trans mb be) ha,matrix_bound_mono (Nat.le_trans mb be) hu,
    matrix_bound_mono ze z,matrix_bound_mono le l,matrix_bound_mono (Nat.le_trans bb be) block,?_,?_⟩
  · intro pre post split
    exact matrix_bound_mono ze (closure_prefix_bounded A labels ha pre post split)
  · intro s small
    have every := binary_intermediates_bounded
      (productWork (productWork (closureWork A labels).value U).value (closureWork A labels).value).value block K s small
    exact ⟨matrix_bound_mono scale every.2.1,matrix_bound_mono scale every.2.2.1,
      matrix_bound_mono scale every.2.2.2.1,fun odd => matrix_bound_mono scale (every.2.2.2.2 odd)⟩

theorem actual_matrix_stages (I : Instance) (b : Nat) (h : InputFits I b) (C : Cache I)
    (c : Component) (neg : Bool) :
    let q := (queryPreparation I C c true neg).value
    StagesBound (3*(2^b)) I.params.K q.matrices.zero q.matrices.one q.labels :=
  all_matrix_stages_bounded _ _ _ (actual_query_adjacencies I b h C c neg).1
    (actual_query_adjacencies I b h C c neg).2 I.params.K

theorem stage_envelope_actual (I : Instance) (b : Nat) (c : Component) (q : PreparedQuery I c) :
    stageEnvelope q.vertices.length I.params.K (3*(2^b))=matrixEnvelope I b := by
  rw [stageEnvelope,envelope_identity]
  rw [congrArg List.length q.agrees]
  rfl

theorem intermediate_dot_width (I : Instance) (b : Nat) {n : Nat} (A D : Dense n)
    (ha : MatrixBound (matrixEnvelope I b) A) (hd : MatrixBound (matrixEnvelope I b) D)
    (i j : Fin n) (xs : List (Fin n)) (w : Int) (finite : (dotWork A D i j xs).value=.finite w) :
    intWidth w≤priceProfitWidth I b+1 := by
  have dot := dot_operands_bounded A D ha hd i j xs
  rw [finite] at dot
  change w.natAbs≤matrixEnvelope I b+matrixEnvelope I b at dot
  have envelope := envelope_power_bound I b
  have twice := Nat.add_le_add envelope envelope
  have large : w.natAbs≤2^(b+ceilLog2 (I.params.K+1)+2*countLog I+11) := by
    rw [show b+ceilLog2 (I.params.K+1)+2*countLog I+11=
      (b+ceilLog2 (I.params.K+1)+2*countLog I+10)+1 by omega,Nat.pow_succ,Nat.mul_two]
    omega
  exact magnitude_power_width w _ large

end Bit
end Ohlc
