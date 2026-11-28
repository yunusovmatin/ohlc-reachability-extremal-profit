import Ohlc.PreparationCandidateBounds

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

def intFieldBits (x : Int) : Nat := 2*intWidth x+1
def natFieldBits (x : Nat) : Nat := 2*natWidth x+1

def liveSize : Live → Nat
  | .waiting => 1
  | .active h => 1+intFieldBits h

def vertexSize : Vertex → Nat
  | .boundary i l => 2+natFieldBits i+liveSize l
  | .postLoss i _ => 3+natFieldBits i
  | .terminal _ => 4

def codeSize : Code → Nat
  | .noStop i l => 4+natFieldBits i+liveSize l
  | .firstLoss i l f | .firstDisable i l f => 4+natFieldBits i+liveSize l+intFieldBits f
  | .repeatLoss i _ f | .repeatDisable i _ f | .finishActive i _ f => 5+natFieldBits i+intFieldBits f
  | .finishWaiting i => 4+natFieldBits i
  | .marking l => 4+liveSize l
  | .padding _ => 6

def wordBudget (I : Instance) (b : Nat) : Nat := b+ceilLog2 (I.params.K+1)+6*countLog I+40

theorem budget_positive (I : Instance) (b : Nat) : 1≤wordBudget I b := by unfold wordBudget; omega

theorem critical_field_width (I : Instance) (b : Nat) (fit : InputFits I b) (x : Int)
    (hx : x∈I.critical) : intWidth x≤wordBudget I b := by
  have abs := critical_magnitude I b fit x hx
  have price : intWidth x≤b+4 := small_price_width x b (by omega)
  unfold wordBudget
  omega

theorem bounded_index_width (I : Instance) (b i : Nat) (hi : i≤N I+1) : natWidth i≤wordBudget I b := by
  have power := Nat.le_trans hi (count_power_bound I)
  have width := nat_width_at_power i (countLog I) power
  unfold wordBudget
  omega

theorem retained_size_bound (I : Instance) (b : Nat) (fit : InputFits I b) (l : Live)
    (retained : liveRetained I l) : liveSize l≤2*wordBudget I b+2 := by
  cases l with
  | waiting => dsimp only [liveSize]; omega
  | active h =>
    have width := critical_field_width I b fit h retained
    dsimp only [liveSize,intFieldBits]
    omega

theorem generated_code_size (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code)
    (fields : CodeFields I e) : codeSize e≤8*wordBudget I b+12 := by
  have pos := budget_positive I b
  cases e with
  | noStop i l =>
    have index := bounded_index_width I b i (by have h := fields.1; omega)
    have live := retained_size_bound I b fit l fields.2
    dsimp only [codeSize,natFieldBits]; omega
  | firstLoss i l f | firstDisable i l f =>
    have index := bounded_index_width I b i (by have h := fields.1; omega)
    have live := retained_size_bound I b fit l fields.2.1
    have price := critical_field_width I b fit f fields.2.2
    dsimp only [codeSize,natFieldBits,intFieldBits]; omega
  | repeatLoss i z f | repeatDisable i z f | finishActive i z f =>
    have index := bounded_index_width I b i (by have h := fields.1; omega)
    have price := critical_field_width I b fit f fields.2
    dsimp only [codeSize,natFieldBits,intFieldBits]; omega
  | finishWaiting i =>
    change i<N I at fields
    have index := bounded_index_width I b i (by have h := fields; omega)
    dsimp only [codeSize,natFieldBits]; omega
  | marking l =>
    have live := retained_size_bound I b fit l fields
    dsimp only [codeSize]; omega
  | padding t => dsimp only [codeSize]; omega

theorem generated_vertex_size (I : Instance) (b : Nat) (fit : InputFits I b) (v : Vertex)
    (fields : VertexFields I v) : vertexSize v≤6*wordBudget I b+8 := by
  have pos := budget_positive I b
  cases v with
  | boundary i l =>
    have index := bounded_index_width I b i (by have h := fields.1; omega)
    have live := retained_size_bound I b fit l fields.2
    dsimp only [vertexSize,natFieldBits]; omega
  | postLoss i z =>
    change i<N I at fields
    have index := bounded_index_width I b i (by have h := fields; omega)
    dsimp only [vertexSize,natFieldBits]; omega
  | terminal t => dsimp only [vertexSize]; omega

theorem generated_gain_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code)
    (fields : CodeFields I e) : (weight I e).natAbs≤3*(2^b) := by
  cases e with
  | firstLoss i l f | firstDisable i l f => exact stopped_gain_magnitude I b fit f fields.2.2
  | repeatLoss i z f | repeatDisable i z f => exact stopped_gain_magnitude I b fit f fields.2
  | marking l =>
    have marking := marking_gain_magnitude I b fit l
    change (mark I.params (boundaryPrice I (N I)) l).natAbs≤3*(2^b)
    omega
  | _ => simp [weight]

theorem rejected_candidates_also_bounded (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    intWidth (evaluateEdge I C c pad e).value.gain≤b+4 ∧ codeSize e≤8*wordBudget I b+12 := by
  have fields := measured_candidate_fields I C c e mem
  have bounded := generated_gain_bound I b fit e fields
  have eq := (edge_fields I C c pad e).2.2.2
  rw [eq]
  exact ⟨small_price_width _ b bounded,generated_code_size I b fit e fields⟩

end PrepareBit
end Ohlc
