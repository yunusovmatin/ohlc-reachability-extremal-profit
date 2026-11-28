import Ohlc.IntegrationExecution
set_option autoImplicit false
namespace Ohlc
namespace Integration
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena

/-- Combined capacity, including the entire pre-existing canonical arena. -/
theorem canonical_loop_room (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    (executeCanonical I b fit).heap.next+4*(candidatesBits I C c).value.length+3<2^(globalWidth I b) := by
  have old:=(canonicalRun I b fit).next_le
  have count:=actual_candidate_count I C c
  have grow : (N I+1)^2≤(N I+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have unit : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  have cap:=global_cubic_capacity I b
  change (executeCanonical I b fit).heap.next≤233*(N I+1)^2 at old
  omega

theorem shared_segment_polynomial (I : Instance) (b : Nat) (C : Cache I) (c : Component)
    (H : Heap (globalWidth I b)) (old : H.next≤233*(N I+1)^2) (n : Nat)
    (next : n≤H.next+3+4*(candidatesBits I C c).value.length) : n≤6000*(N I+1)^3 := by
  have count:=actual_candidate_count I C c
  have grow : (N I+1)^2≤(N I+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
  have unit : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

theorem shared_words_polynomial (I : Instance) (C : Cache I) (c : Component) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) (old words : Nat) (previous : old≤1434*(N I+1)^2)
    (cost : words≤old+4*vs.length+6+(candidatesBits I C c).value.length*(3*vs.length+23)) :
    words≤170000*(N I+1)^5 := by
  let A:=N I+1
  have count:=actual_candidate_count I C c
  have size:=supplied_vertices_size I vs agree
  have one : 1≤A^2:=Nat.one_le_pow _ _ (by dsimp only [A]; omega)
  have up : A^2≤A^5:=Nat.pow_le_pow_right (by dsimp only [A]; omega) (by decide)
  have factor : 3*vs.length+23≤119*A^2 := by change vs.length≤32*A^2 at size; omega
  have prod:=Nat.mul_le_mul count factor
  have eq : (1401*A^3)*(119*A^2)=166719*A^5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using monomial_product 3 2 1401 119 A
  change (candidatesBits I C c).value.length*(3*vs.length+23)≤(1401*A^3)*(119*A^2) at prod
  rw [eq] at prod
  have front : old+4*vs.length+6≤1568*A^2 := by
    change vs.length≤32*A^2 at size
    change old≤1434*A^2 at previous
    omega
  change words≤170000*A^5
  omega

/-- The stored header is framed like any other live object. -/
theorem index_node_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (p : IndexPacket q) (rep : IndexNode H large ptr p) : IndexNode J large ptr p :=
  ⟨Nat.lt_of_lt_of_le rep.live ext.next,by rw [ext.frame ptr rep.live]; exact rep.tag,
    by rw [ext.frame ptr rep.live]; exact rep.length,fun i=>(ext.frame ptr rep.live _).trans (rep.fields i)⟩

/-- Preservation also holds after every partial consume, not only at its end. -/
theorem shared_prefix_extension (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (vs : List Vertex) (agree : vs=Bridge.vertices I)
    (dim : Dimension (globalWidth I b) vs.length) (H : Heap (globalWidth I b))
    (p : PreparedFrom I b C c vs dim H) (k : Nat) (bound : k≤p.state.remaining) :
    Extension H (consume I b fit C c pad neg vs agree dim k p.state bound p.cost).1.heap :=
  @extension_trans (globalWidth I b) H p.state.heap _ p.extended
    (consume_extension I b fit C c pad neg vs agree dim k p.state bound p.cost)

end Integration
end Ohlc
