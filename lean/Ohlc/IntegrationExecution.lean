import Ohlc.IntegrationCompletion
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

structure SharedResult (I : Instance) (b : Nat) (C : Cache I) (c : Component) where
  state : Cursor I b C c
  firstCode : Word (globalWidth I b)
  cost : Nat

structure SharedRun (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (dim : Dimension (globalWidth I b) vs.length)
    (H : Heap (globalWidth I b)) where
  result : SharedResult I b C c
  matrices : PairRep result.state.heap result.state.refs dim (GraphBit.scatterPreparation I b C c pad neg vs agree).value
  codes : CodesRep result.state.heap (global_large I b) result.firstCode (candidatesBits I C c).value
  empty : result.state.ptr=zeroWord (globalWidth I b) ∧ result.state.remaining=0
  extended : Extension H result.state.heap
  next_le : result.state.heap.next≤H.next+3+4*(candidatesBits I C c).value.length
  words_le : result.state.heap.allocatedWords≤H.allocatedWords+4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23)
  raw_cost : result.cost≤(candidatesBits I C c).bitOperations+
    (111*(candidatesBits I C c).value.length+26*vs.length+84)*fee (globalWidth I b)+
    (candidatesBits I C c).value.length*(26000000000*(N I+1)^2*(combinedWidth I b)^2)

def assembleShared (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (p : PreparedFrom I b C c vs dim H) (run : Cursor I b C c × Nat)
    (eq : run=finishFrom I b fit C c pad neg vs agree dim H p) : SharedRun I b C c pad neg vs agree dim H := by
  refine ⟨⟨run.1,p.state.ptr,run.2+16*fee (globalWidth I b)⟩,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [eq]; exact finish_from_semantics I b fit C c pad neg vs agree dim H p
  · rw [eq]; exact finish_from_codes I b fit C c pad neg vs agree dim H p
  · rw [eq]; exact finish_from_empty I b fit C c pad neg vs agree dim H p
  · rw [eq]; exact finish_from_extension I b fit C c pad neg vs agree dim H p
  · rw [eq]; exact finish_from_next I b fit C c pad neg vs agree dim H p
  · rw [eq]; exact finish_from_words I b fit C c pad neg vs agree dim H p
  · have a:=finish_from_raw_cost I b fit C c pad neg vs agree dim H p
    rw [eq]; simp only [Nat.add_mul] at a ⊢; omega

attribute [irreducible] assembleShared

def executeFrom (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (room : H.next+4*(candidatesBits I C c).value.length+3<2^(globalWidth I b)) : SharedRun I b C c pad neg vs agree dim H :=
  let p:=prepareFrom I b fit C c vs dim H room
  let run:=finishFrom I b fit C c pad neg vs agree dim H p
  assembleShared I b fit C c pad neg vs agree dim H p run rfl

attribute [irreducible] executeFrom

theorem shared_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (run : SharedRun I b C c pad neg vs agree dim H) :
    run.result.cost≤40000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let A:=N I+1
  let L:=combinedWidth I b
  have count:=actual_candidate_count I C c
  have size:=supplied_vertices_size I vs agree
  have one3 : 1≤A^3:=Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have up23 : A^2≤A^3:=Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide)
  have up35 : A^3≤A^5:=Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide)
  have factor : 111*(candidatesBits I C c).value.length+26*vs.length+84≤156427*A^3 := by
    change vs.length≤32*A^2 at size
    change (candidatesBits I C c).value.length≤1401*A^3 at count
    omega
  have storage:=Nat.mul_le_mul factor (global_fee_linear I b)
  have storageEq : (156427*A^3)*(16000000*L^2)=2502832000000*A^3*L^2 := by
    calc
      _=(156427*16000000)*A^3*L^2 := by ac_rfl
      _=_ := rfl
  change (111*(candidatesBits I C c).value.length+26*vs.length+84)*fee (globalWidth I b)≤_ at storage
  rw [storageEq] at storage
  have looping:=Nat.mul_le_mul_right (26000000000*A^2*L^2) count
  have loopEq : (1401*A^3)*(26000000000*A^2*L^2)=36426000000000*A^5*L^2 := by
    have h:=congrArg (fun n=>n*L^2) (monomial_product 3 2 1401 26000000000 A)
    simpa only [Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] using h
  rw [loopEq] at looping
  have source:=padded_generation_polynomial I b fit C c
  have raising:=Nat.mul_le_mul_right (L^2) up35
  have first:=Nat.mul_le_mul_left 2502832000000 raising
  have second:=Nat.mul_le_mul_left 92160000000 raising
  have raw:=run.raw_cost
  dsimp only [A,L] at storage looping first second
  simp only [Nat.mul_assoc] at source raw storage looping first second ⊢; omega

end Integration
end Ohlc
