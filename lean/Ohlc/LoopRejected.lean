import Ohlc.LoopTheorem

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem original_rejected_step (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code)
    (rejected : (EagerBit.evaluateBits I C c pad e).value.allowed≠true) :
    (GraphBit.scatterStep I b C c pad neg vs agree D e).value=D := by
  unfold GraphBit.scatterStep
  dsimp only
  rw [dif_neg rejected]

theorem rejected_stored_step (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (H : Heap (globalWidth I b)) (refs : Matrices (globalWidth I b))
    (dim : Dimension (globalWidth I b) vs.length) (ptr : Word (globalWidth I b))
    (fields : CodeFields I (readCodeNode H (global_large I b) ptr).value.1)
    (room : H.next+3<2^(globalWidth I b)) (D : Scatter.Matrices vs.length) (rep : PairRep H refs dim D)
    (rejected : (EagerBit.evaluateBits I C c pad (readCodeNode H (global_large I b) ptr).value.1).value.allowed≠true) :
    PairRep (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).heap
      (storedEdge I b fit C c pad neg vs agree H refs dim ptr fields room).value.1 dim D :=
  pair_target_eq _ _ dim _ _ (step_representation I b fit C c pad neg vs agree H refs dim ptr fields room D rep)
    (original_rejected_step I b C c pad neg vs agree D _ rejected)

end Loop
end Ohlc
