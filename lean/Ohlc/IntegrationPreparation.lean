import Ohlc.CanonicalComponents
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

/-- The exact existing loop interface, now relative to its input heap.
    C and vs are still explicit typed runtime inputs. -/
structure PreparedFrom (I : Instance) (b : Nat) (C : Cache I) (c : Component) (vs : List Vertex)
    (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b)) where
  state : Cursor I b C c
  cost : Nat
  code_rep : CodesRep state.heap (global_large I b) state.ptr (candidatesBits I C c).value
  remaining_eq : state.remaining=(candidatesBits I C c).value.length
  matrix_rep : PairRep state.heap state.refs dim (Scatter.empty vs.length)
  extended : Extension H state.heap
  next_eq : state.heap.next=H.next+3+(candidatesBits I C c).value.length
  words_eq : state.heap.allocatedWords=H.allocatedWords+11*(candidatesBits I C c).value.length+4*vs.length+6
  raw_cost : cost≤(candidatesBits I C c).bitOperations+
    (111*(candidatesBits I C c).value.length+26*vs.length+64)*fee (globalWidth I b)

/-- Append exactly the existing generated codes and initial matrices. No heap
    reset or diagnostic Cache/vertex decoder occurs here. -/
def prepareFrom (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component)
    (vs : List Vertex) (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (room : H.next+4*(candidatesBits I C c).value.length+3<2^(globalWidth I b)) : PreparedFrom I b C c vs dim H :=
  let generated:=candidatesBits I C c
  let codes:=codeStage H (global_large I b) generated.value (actual_codes_fit I b fit C c) (by dsimp only [generated]; omega)
  let vertices:=vertexCount (globalWidth I b) vs
  let count:=countCodes (globalWidth I b) generated.value
  let initial:=initialStage codes.result.heap dim (by rw [codes.next_eq]; dsimp only [generated]; omega)
  let s : Cursor I b C c:=
    ⟨initial.result.heap,codes.result.value,initial.result.value,count.value,
      by rw [initial.next_eq,codes.next_eq,count_codes_value]; dsimp only [generated]; omega,
      by refine ⟨generated.value,(count_codes_value _ _).symm,
          codes_rep_extension initial.extended (global_large I b) _ _ codes.represented,?_⟩
         intro e mem; rw [candidates_bits_value] at mem; exact mem⟩
  ⟨s,generated.bitOperations+codes.result.bitOperations+count.bitOperations+2*vertices.bitOperations+initial.result.bitOperations+24*fee (globalWidth I b),
    codes_rep_extension initial.extended (global_large I b) _ _ codes.represented,
    count_codes_value _ _,initial.matrices,
    @extension_trans (globalWidth I b) H codes.result.heap initial.result.heap codes.extended initial.extended,
    by rw [initial.next_eq,codes.next_eq]; dsimp only [generated]; omega,
    by rw [initial.words_eq,codes.words_eq],
    by
      have hc:=codes.charge; have hi:=initial.charge
      have hv:=vertex_count_charge (globalWidth I b) vs
      have hl:=count_codes_charge (globalWidth I b) generated.value
      change vertices.bitOperations=(3*vs.length+2)*fee (globalWidth I b) at hv
      change count.bitOperations=(3*generated.value.length+2)*fee (globalWidth I b) at hl
      dsimp only [generated] at hc hl ⊢
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at hc hi hl hv ⊢; omega⟩

attribute [irreducible] prepareFrom

/-- Freshness of every earlier live object follows from immutable extension,
    not from renumbering or copying the input heap. -/
theorem prepared_from_frame (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component)
    (vs : List Vertex) (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (room : H.next+4*(candidatesBits I C c).value.length+3<2^(globalWidth I b))
    (a : Word (globalWidth I b)) (live : a.val<H.next) :
    ∀o,(prepareFrom I b fit C c vs dim H room).state.heap.memory a o=H.memory a o :=
  (prepareFrom I b fit C c vs dim H room).extended.frame a live

end Integration
end Ohlc
