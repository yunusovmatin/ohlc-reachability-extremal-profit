import Ohlc.ScatterOutputs

set_option autoImplicit false
namespace Ohlc
namespace Scatter
open Weighted Tropical

/-- One charge per visited list node, plus a conservative fixed-record equality/index charge.
    The nil node is inspected as well. -/
def memberCharge {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 1
  | y::ys => 8+(if x=y then 0 else memberCharge x ys)

theorem member_charge_bound {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memberCharge x xs≤8*xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons y ys ih => simp only [memberCharge,List.length_cons]; split <;> omega

def uniqueCharge {α : Type} [DecidableEq α] : List α → Nat
  | [] => 1
  | x::xs =>
    let tail := uniqueFast xs
    uniqueCharge xs+memberCharge x tail+3

theorem unique_fast_length {α : Type} [DecidableEq α] (xs : List α) :
    (uniqueFast xs).length≤xs.length := by
  rw [unique_fast_agrees]
  exact Efficient.unique_length xs

theorem unique_charge_bound {α : Type} [DecidableEq α] (xs : List α) :
    uniqueCharge xs≤8*((xs.length+1)*(xs.length+1)) := by
  induction xs with
  | nil => change 1≤8; omega
  | cons x xs ih =>
    have mem := member_charge_bound x (uniqueFast xs)
    have len := unique_fast_length xs
    have bound := Nat.mul_le_mul_left 8 len
    simp only [uniqueCharge,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul] at ih ⊢
    omega

/-- Uses exactly the same head equality decisions as locate; charges traversal and index increments. -/
def lookupCharge (x : Vertex) : List Vertex → Nat
  | [] => 1
  | y::ys => 8+(if x=y then 0 else lookupCharge x ys)

theorem lookup_charge_bound (x : Vertex) (xs : List Vertex) : lookupCharge x xs≤8*xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons y ys ih => simp only [lookupCharge,List.length_cons]; split <;> omega

/-- Deferred charges cover the *evaluation* of the original legal predicate and
    source/target/weight records. They are explicit parameters, not assumed free. -/
def stepCharge (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) (e : Code) : Nat :=
  deferred e+24+if Bridge.Legal I c pad e then
    lookupCharge (source I e) vs+lookupCharge (target I e) vs+4*vs.length else 0

def loopCharge (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) : List Code → Nat
  | [] => 0
  | e::es => stepCharge I c pad vs deferred e+loopCharge I c pad vs deferred es

theorem step_charge_bound (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) (e : Code) :
    stepCharge I c pad vs deferred e≤deferred e+20*vs.length+26 := by
  have a := lookup_charge_bound (source I e) vs
  have b := lookup_charge_bound (target I e) vs
  unfold stepCharge
  split <;> omega

theorem loop_charge_bound (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) (es : List Code) :
    loopCharge I c pad vs deferred es≤natSum es deferred+es.length*(20*vs.length+26) := by
  induction es with
  | nil => simp [loopCharge,natSum]
  | cons e es ih =>
    have step := step_charge_bound I c pad vs deferred e
    simp only [loopCharge,natSum,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def prepareCharge (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) : Nat :=
  2*(vs.length*vs.length)+loopCharge I c pad vs deferred (paddedCandidates I c)

theorem preparation_charge_bound (I : Instance) (c : Component) (pad : Bool) (vs : List Vertex)
    (deferred : Code → Nat) :
    prepareCharge I c pad vs deferred≤
      2*(vs.length*vs.length)+natSum (paddedCandidates I c) deferred+
      (paddedCandidates I c).length*(20*vs.length+26) := by
  have h := loop_charge_bound I c pad vs deferred (paddedCandidates I c)
  unfold prepareCharge
  omega

def nodeVisits (es : List Code) : Nat :=
  match es with | [] => 0 | _::tail => 1+nodeVisits tail

theorem scatter_visits_once (es : List Code) : nodeVisits es=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [nodeVisits,List.length_cons,ih]; omega

theorem prepare_edge_count (I : Instance) (c : Component) :
    nodeVisits (paddedCandidates I c)≤1400*((N I+1)*((N I+1)*(N I+1)))+1 := by
  rw [scatter_visits_once]
  exact padded_cubic_bound I c

theorem actual_preparation_charge_bound (I : Instance) (c : Component) (pad : Bool)
    (deferred : Code → Nat) :
    prepareCharge I c pad (vertices I) deferred≤
      2*((32*((N I+1)*(N I+1)))*(32*((N I+1)*(N I+1))))+
      natSum (paddedCandidates I c) deferred+
      (1400*((N I+1)*((N I+1)*(N I+1)))+1)*(20*(32*((N I+1)*(N I+1)))+26) := by
  have d : (vertices I).length≤32*((N I+1)*(N I+1)) := by
    rw [vertices_agree]; exact Efficient.dimension_bound I
  have e := padded_cubic_bound I c
  have base := preparation_charge_bound I c pad (vertices I) deferred
  have square := Nat.mul_le_mul d d
  have twice := Nat.mul_le_mul_left 2 square
  have width : 20*(vertices I).length+26≤20*(32*((N I+1)*(N I+1)))+26 := by
    have h := Nat.mul_le_mul_left 20 d; omega
  have edges := Nat.mul_le_mul e width
  omega

/-- List-index traversal and rank-record arithmetic are separate from matrix closure comparisons. -/
def rankRecordCharge (I : Instance) : Vertex → Nat
  | .boundary _ _ | .postLoss _ _ => 4
  | .terminal _ => I.bars.length+6

def rankCharge (I : Instance) (vs : List Vertex) : Nat :=
  natSum (List.finRange vs.length) (fun i => 8*(i.val+1)+rankRecordCharge I vs[i])

theorem rank_record_charge_bound (I : Instance) (v : Vertex) :
    rankRecordCharge I v≤I.bars.length+6 := by cases v <;> simp [rankRecordCharge]

theorem rank_charge_bound (I : Instance) (vs : List Vertex) :
    rankCharge I vs≤vs.length*(8*vs.length+I.bars.length+6) := by
  have h := nat_sum_bound (List.finRange vs.length)
    (fun i => 8*(i.val+1)+rankRecordCharge I vs[i]) (8*vs.length+I.bars.length+6) (by
      intro i _
      have bound := rank_record_charge_bound I vs[i]
      have idx := i.isLt
      dsimp only
      omega)
  simpa only [rankCharge,List.length_finRange] using h

end Scatter
end Ohlc
