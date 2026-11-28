import Ohlc.StorageCommands

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

theorem generated_signed_fits (I : Instance) (b : Nat) (fit : InputFits I b)
    (C : Cache I) (c : Component) (pad neg : Bool) (e : Code) (fields : CodeFields I e) :
    Fits (globalWidth I b) (.finite (Bridge.sign neg (EagerBit.evaluateBits I C c pad e).value.gain)) := by
  have small := generated_gain_bound I b fit e fields
  have eq := (edge_fields I C c pad e).2.2.2
  rw [evaluate_bits_value,eq]
  dsimp only [Fits,Bridge.sign]
  have power := Nat.pow_le_pow_right (by decide : 0<2) (global_width_covers_price I b)
  have bigger : 3*2^b<2^(b+4) := by
    rw [Nat.pow_add]
    change 3*2^b<2^b*16
    have pos := Nat.two_pow_pos b
    omega
  cases neg <;> simp only [Bool.false_eq_true,if_false,if_true,Int.natAbs_neg] <;> omega

/-- Value compiler only. The global preparation-front-end representation and
    command-tape construction costs are not claimed by this definition. -/
def instruction (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) : Transfer (globalWidth I b) vs.length :=
  let checked := EagerBit.evaluateBits I C c pad e
  if allowed : checked.value.allowed=true then
    let legal := (evaluate_bits_legal I C c pad e).mp allowed
    let edgeFields := edge_fields I C c pad e
    let s := lookupBits I b vs checked.value.origin (by
      rw [evaluate_bits_value,edgeFields.1,agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal))
    let t := lookupBits I b vs checked.value.destination (by
      rw [evaluate_bits_value,edgeFields.2.1,agree]
      exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal))
    let w := encodeWeight (globalWidth I b)
      (by have h := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤globalWidth I b by dsimp only [globalWidth]; omega); change 16≤2^(globalWidth I b) at h; omega)
      (.finite (Bridge.sign neg checked.value.gain)) (generated_signed_fits I b fit C c pad neg e fields)
    .update (!(checked.value.units==0)) s.value t.value w
  else .skip

theorem instruction_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) (D : Scatter.Matrices vs.length) :
    transferValue D (instruction I b fit C c pad neg vs agree e fields)=
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value := by
  unfold instruction GraphBit.scatterStep
  dsimp only
  split
  · simp only [transferValue,decode_encode_weight]
    by_cases h : (EagerBit.evaluateBits I C c pad e).value.units=0
    · simp [h]
    · simp [h]
  · rfl

theorem graph_step_storage_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (e : Code) (fields : CodeFields I e) (H : Heap (globalWidth I b)) (p : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (room : H.next+2<2^(globalWidth I b))
    (D : Scatter.Matrices vs.length) (rep : PairRep H p dim D) :
    PairRep (transfer H p dim room (instruction I b fit C c pad neg vs agree e fields)).heap
      (transfer H p dim room (instruction I b fit C c pad neg vs agree e fields)).value dim
      (GraphBit.scatterStep I b C c pad neg vs agree D e).value := by
  rw [←instruction_value I b fit C c pad neg vs agree e fields D]
  exact transfer_rep H p dim room D rep _

def instructions (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (es : List Code) → (∀e∈es,CodeFields I e) → List (Transfer (globalWidth I b) vs.length)
  | [],_ => []
  | e::es,all => instruction I b fit C c pad neg vs agree e (all e List.mem_cons_self)::
      instructions I b fit C c pad neg vs agree es (fun x hx => all x (List.mem_cons_of_mem e hx))

theorem instructions_length (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (es : List Code) (all : ∀e∈es,CodeFields I e) :
    (instructions I b fit C c pad neg vs agree es all).length=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [instructions,List.length_cons,ih]

theorem instructions_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (es : List Code) (all : ∀e∈es,CodeFields I e) (D : Scatter.Matrices vs.length) :
    runValue (instructions I b fit C c pad neg vs agree es all) D=
      (GraphBit.scatterLoop I b C c pad neg vs agree es D).value := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih => simp only [instructions,runValue,GraphBit.scatterLoop,instruction_value,ih]

theorem graph_loop_storage_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (es : List Code) (all : ∀e∈es,CodeFields I e)
    (H : Heap (globalWidth I b)) (p : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length)
    (room : H.next+2*(instructions I b fit C c pad neg vs agree es all).length<2^(globalWidth I b))
    (D : Scatter.Matrices vs.length) (rep : PairRep H p dim D) :
    PairRep (run dim (instructions I b fit C c pad neg vs agree es all) H p room).heap
      (run dim (instructions I b fit C c pad neg vs agree es all) H p room).value dim
      (GraphBit.scatterLoop I b C c pad neg vs agree es D).value := by
  rw [←instructions_value I b fit C c pad neg vs agree es all D]
  exact run_rep dim _ H p room D rep

theorem actual_candidate_fields (I : Instance) (C : Cache I) (c : Component) :
    ∀e∈(candidatesBits I C c).value,CodeFields I e := by
  intro e mem
  rw [candidates_bits_value] at mem
  exact measured_candidate_fields I C c e mem

theorem graph_preparation_storage_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (p : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length)
    (room : H.next+2*(instructions I b fit C c pad neg vs agree (candidatesBits I C c).value
      (actual_candidate_fields I C c)).length<2^(globalWidth I b))
    (rep : PairRep H p dim (Scatter.empty vs.length)) :
    PairRep (run dim (instructions I b fit C c pad neg vs agree (candidatesBits I C c).value
      (actual_candidate_fields I C c)) H p room).heap
      (run dim (instructions I b fit C c pad neg vs agree (candidatesBits I C c).value
      (actual_candidate_fields I C c)) H p room).value dim
      (GraphBit.scatterPreparation I b C c pad neg vs agree).value :=
  graph_loop_storage_value I b fit C c pad neg vs agree _ _ H p dim room _ rep

end Storage
end Ohlc
