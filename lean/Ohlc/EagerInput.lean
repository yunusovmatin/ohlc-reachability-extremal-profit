import Ohlc.EagerGuards

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

def VertexBound (n m : Nat) : Vertex → Prop
  | .boundary i l => i≤n ∧ LiveBound m l
  | .postLoss i _ => i≤n
  | .terminal _ => True

theorem params_bound (I : Instance) (b : Nat) (fit : InputFits I b) : ParamBound (2^b) I.params :=
  ⟨Nat.le_of_lt (input_entry_magnitude I b fit),Nat.le_of_lt (input_distance_magnitude I b fit)⟩

theorem bar_bound (I : Instance) (b : Nat) (fit : InputFits I b) (i : Nat) :
    CandleBound (2^b) (bar I i) := candle_fields_magnitude I b fit _ (bar_member I i)

theorem retained_bound (I : Instance) (b : Nat) (fit : InputFits I b) (l : Live)
    (hl : liveRetained I l) : LiveBound (2^b) l := by
  cases l with
  | waiting => trivial
  | active h => exact critical_magnitude I b fit h hl

theorem max_abs_bound (m : Nat) (x y : Int) (hx : x.natAbs≤m) (hy : y.natAbs≤m) :
    (max x y).natAbs≤m := by
  by_cases h : x≤y <;> simp [Int.max_def,h] <;> assumption

theorem no_stop_target_bound (P : Params) (m : Nat) (c : Candle) (prices : CandleBound m c)
    (l : Live) (hl : LiveBound m l) : LiveBound m (noStopTarget P c l) := by
  cases l with
  | waiting => dsimp only [noStopTarget]; split; trivial; exact prices.2.1
  | active h => exact max_abs_bound m h c.H hl prices.2.1

theorem source_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (he : CodeFields I e) :
    VertexBound (N I) (2^b) (source I e) := by
  cases e with
  | noStop i l | firstLoss i l f | firstDisable i l f =>
    exact ⟨Nat.le_of_lt he.1,retained_bound I b fit l (by first | exact he.2 | exact he.2.1)⟩
  | repeatLoss i z f | repeatDisable i z f | finishActive i z f => exact Nat.le_of_lt he.1
  | finishWaiting i => exact Nat.le_of_lt he
  | marking l => exact ⟨Nat.le_refl _,retained_bound I b fit l he⟩
  | padding t => trivial

theorem target_bound (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (he : CodeFields I e) :
    VertexBound (N I) (2^b) (target I e) := by
  cases e with
  | noStop i l => exact ⟨by have h := he.1; omega,
      no_stop_target_bound I.params _ (bar I i) (bar_bound I b fit i) l (retained_bound I b fit l he.2)⟩
  | firstLoss i l f => exact Nat.le_of_lt he.1
  | repeatLoss i z f => exact Nat.le_of_lt he.1
  | firstDisable i l f | repeatDisable i z f | marking l | padding t => trivial
  | finishWaiting i => exact ⟨by change i<N I at he; omega,by trivial⟩
  | finishActive i z h => exact ⟨by have hi := he.1; omega,critical_magnitude I b fit h he.2⟩

theorem width_from_magnitude (I : Instance) (b : Nat) (x : Int) (bound : x.natAbs≤2^b) :
    intWidth x≤wordBudget I b := by
  have width := small_price_width x b (by omega)
  dsimp only [wordBudget]
  omega

theorem live_size_bound (I : Instance) (b : Nat) (l : Live) (hl : LiveBound (2^b) l) :
    liveSize l≤2*wordBudget I b+2 := by
  cases l with
  | waiting => dsimp [liveSize]; omega
  | active h =>
    have width := width_from_magnitude I b h hl
    dsimp only [liveSize,intFieldBits]; omega

theorem vertex_size_bound (I : Instance) (b : Nat) (v : Vertex) (hv : VertexBound (N I) (2^b) v) :
    vertexSize v≤6*wordBudget I b+8 := by
  have positive := budget_positive I b
  cases v with
  | boundary i l =>
    have iw := bounded_index_width I b i (by have h := hv.1; omega)
    have ls := live_size_bound I b l hv.2
    dsimp only [vertexSize,natFieldBits]; omega
  | postLoss i z =>
    have iw := bounded_index_width I b i (by change i≤N I at hv; omega)
    dsimp only [vertexSize,natFieldBits]; omega
  | terminal t => dsimp only [vertexSize]; omega

theorem generated_endpoint_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    VertexBound (N I) (2^b) (evaluateEdge I C c pad e).value.origin ∧
    VertexBound (N I) (2^b) (evaluateEdge I C c pad e).value.destination ∧
    vertexSize (evaluateEdge I C c pad e).value.origin≤6*wordBudget I b+8 ∧
    vertexSize (evaluateEdge I C c pad e).value.destination≤6*wordBudget I b+8 ∧
    (evaluateEdge I C c pad e).value.units≤1 := by
  have fields := measured_candidate_fields I C c e mem
  have sb := source_bound I b fit e fields
  have tb := target_bound I b fit e fields
  have eq := edge_fields I C c pad e
  rw [eq.1,eq.2.1,eq.2.2.1]
  exact ⟨sb,tb,vertex_size_bound I b _ sb,vertex_size_bound I b _ tb,by cases e <;> simp only [resource] <;> omega⟩

def CandleWidth (w : Nat) (c : Candle) : Prop :=
  intWidth c.O≤w ∧ intWidth c.H≤w ∧ intWidth c.L≤w ∧ intWidth c.C≤w

theorem candle_width (I : Instance) (b : Nat) (c : Candle) (hc : CandleBound (2^b) c) :
    CandleWidth (wordBudget I b) c := ⟨width_from_magnitude I b _ hc.1,
      width_from_magnitude I b _ hc.2.1,width_from_magnitude I b _ hc.2.2.1,width_from_magnitude I b _ hc.2.2.2⟩

theorem candle_size_bound (w : Nat) (c : Candle) (hc : CandleWidth w c) : candleSize c≤8*w+8 := by
  rcases hc with ⟨ho,hh,hl,hc⟩
  dsimp only [candleSize,intFieldBits]; omega

end EagerBit
end Ohlc
