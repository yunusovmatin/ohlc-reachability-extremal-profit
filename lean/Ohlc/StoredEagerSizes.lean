import Ohlc.StoredEagerReadCosts
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem width_global (I : Instance) (b : Nat) (x : Int) (h : x.natAbs≤2^b) : intWidth x≤globalWidth I b :=
  Nat.le_trans (width_from_magnitude I b x h) (word_budget_global I b).1

theorem vertex_size_global (I : Instance) (b : Nat) (v : Vertex) (h : VertexBound (N I) (2^b) v) :
    vertexSize v≤6*globalWidth I b+8 :=
  Nat.le_trans (vertex_size_bound I b v h) (by have w:=(word_budget_global I b).1; omega)

theorem generated_code_size_global (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (fields : CodeFields I e) :
    codeSize e≤12*globalWidth I b+16 := by
  have size:=generated_code_size I b fit e fields
  have w:=(word_budget_global I b).1
  omega

end StoredEager
end Ohlc
