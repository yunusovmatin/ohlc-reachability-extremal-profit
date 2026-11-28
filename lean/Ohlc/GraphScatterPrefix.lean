import Ohlc.GraphIndexBits

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

/-- Deliberately NOT BitWork: prefixCharge excludes matrix/storage operations. -/
structure ScatterPrefix (n : Nat) where
  value : Scatter.Matrices n
  prefixCharge : Nat

def scatterStep (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) : ScatterPrefix vs.length :=
  let checked := EagerBit.evaluateBits I C c pad e
  if allowed : checked.value.allowed=true then
    let legal := (evaluate_bits_legal I C c pad e).mp allowed
    let fields := edge_fields I C c pad e
    let source := lookupBits I b vs checked.value.origin (by
      rw [evaluate_bits_value,fields.1,agree]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal))
    let target := lookupBits I b vs checked.value.destination (by
      rw [evaluate_bits_value,fields.2.1,agree]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal))
    let weight := Weight.finite (Bridge.sign neg checked.value.gain)
    let result := if checked.value.units=0 then
      ⟨Scatter.setCell D.zero source.value target.value (choose (entries D.zero source.value target.value) weight),D.one⟩
      else ⟨D.zero,Scatter.setCell D.one source.value target.value (choose (entries D.one source.value target.value) weight)⟩
    ⟨result,checked.bitOperations+source.bitOperations+target.bitOperations⟩
  else ⟨D,checked.bitOperations⟩

theorem scatter_step_value (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) :
    (scatterStep I b C c pad neg vs agree D e).value=(stepWork I C c pad neg vs agree D e).value := by
  unfold scatterStep stepWork
  simp only [evaluate_bits_value]
  split <;> simp only [lookup_bits_value]

def scatterLoop (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : List Code → Scatter.Matrices vs.length → ScatterPrefix vs.length
  | [],D => ⟨D,0⟩
  | e::es,D =>
      let head := scatterStep I b C c pad neg vs agree D e
      let tail := scatterLoop I b C c pad neg vs agree es head.value
      ⟨tail.value,head.prefixCharge+tail.prefixCharge⟩

theorem scatter_loop_value (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (es : List Code) (D : Scatter.Matrices vs.length) :
    (scatterLoop I b C c pad neg vs agree es D).value=(loopWork I C c pad neg vs agree es D).value := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih => simp only [scatterLoop,loopWork,ih,scatter_step_value]

def scatterPreparation (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : ScatterPrefix vs.length :=
  let edges := candidatesBits I C c
  let result := scatterLoop I b C c pad neg vs agree edges.value (Scatter.empty vs.length)
  ⟨result.value,edges.bitOperations+result.prefixCharge⟩

theorem scatter_preparation_value (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (scatterPreparation I b C c pad neg vs agree).value=(prepareWork I C c pad neg vs agree).value := by
  simp only [scatterPreparation,prepareWork,scatter_loop_value,candidates_bits_value]

theorem scatter_preparation_adjacency (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (r : Nat) (i j : Bridge.Index I) :
    entries (Scatter.atResource (scatterPreparation I b C c pad neg (Bridge.vertices I) rfl).value r) i j=
      Bridge.adjacency I c pad neg r i j := by
  rw [scatter_preparation_value,prepare_work_value,Preparation.prepare_agrees]
  exact congrFun (congrFun (Scatter.prepare_canonical I c pad neg r) i) j

end GraphBit
end Ohlc
