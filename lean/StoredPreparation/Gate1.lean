import StoredPreparation.Consumer

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena
attribute [local irreducible] compilePacket checked consume

theorem header_extension (I : Instance) (b : Nat) {H J : Heap (globalWidth I b)}
    (ext : Extension H J) (header : Word (globalWidth I b)) (ready : HeaderReady I b H header) :
    HeaderReady I b J header := by
  obtain ⟨p,pr,count,cache,vs⟩:=ready
  exact ⟨p,Integration.index_node_extension ext (global_large I b) header p pr,count,
    cache_rep_extension I ext (global_large I b) p.cache _ cache,
    vertices_rep_extension ext (global_large I b) p.vertices _ vs⟩

theorem consume_header (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    HeaderReady I b (consume I b fit H header ptr refs n dim c pad neg ready room).heap header :=
  header_extension I b (consume_extension I b fit H header ptr refs n dim c pad neg ready room) header ready.1

theorem consume_cost_projection (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    (consume I b fit H header ptr refs n dim c pad neg ready room).bitOperations=
      (compilePacket I b fit H header ptr c pad neg ready).bitOperations+16*fee (globalWidth I b)+
      (emitConsume H (global_large I b) refs dim room (instruction I b fit H header ptr n c pad neg ready)).bitOperations+
      16*fee (globalWidth I b) :=
  congrArg (fun a=>a.bitOperations) (consume.eq_def I b fit H header ptr refs n dim c pad neg ready room)

theorem consume_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (size : n≤32*(N I+1)^2) (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    (consume I b fit H header ptr refs n dim c pad neg ready room).bitOperations≤
      34000000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have first:=compile_cost I b fit H header ptr c pad neg ready
  have matrix:=emit_consume_cost H (global_large I b) refs dim room
    (instruction I b fit H header ptr n c pad neg ready)
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have factor : 24*n+157≤925*(N I+1)^2:=by omega
  have scaled:=Nat.mul_le_mul factor (global_fee_linear I b)
  have normal : (925*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=
      14800000000*(N I+1)^2*(combinedWidth I b)^2:=by
    calc
      _=(925*16000000)*(N I+1)^2*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [normal] at scaled
  rw [consume_cost_projection]
  have sum : (emitConsume H (global_large I b) refs dim room
      (instruction I b fit H header ptr n c pad neg ready)).bitOperations+32*fee (globalWidth I b)≤
      (24*n+157)*fee (globalWidth I b):=by
    simp only [Nat.add_mul] at matrix ⊢;omega
  have bound:=Nat.le_trans sum scaled
  simp only [Nat.mul_assoc] at first bound ⊢
  omega

theorem consume_capacity (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c)
    (room : H.next+3<2^(globalWidth I b)) :
    (consume I b fit H header ptr refs n dim c pad neg ready room).heap.next<2^(globalWidth I b) :=
  Nat.lt_of_le_of_lt (consume_next_bound I b fit H header ptr refs n dim c pad neg ready room) room

/-- Gate 1 local root for every generated node, all five components and both
    signs. Header/data representations are local PRECONDITIONS, not oracles.
    The program's runtime arguments contain no C/vs/e. -/
theorem stored_consumer_root (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (c : Component) (pad neg : Bool)
    (head : HeaderReady I b H header) (e : Code) (es : List Code)
    (codes : CodesRep H (global_large I b) ptr (e::es)) (generated : e∈CandidateArena.reference I c)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length)
    (D : Scatter.Matrices (Bridge.vertices I).length) (rep : PairRep H refs dim D)
    (room : H.next+3<2^(globalWidth I b)) :
    let ready : Ready I b H header ptr c:=⟨head,e,es,codes,generated⟩
    let run:=consume I b fit H header ptr refs (Bridge.vertices I).length dim c pad neg ready room
    PairRep run.heap run.value.1 dim
      (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value ∧
    HeaderReady I b run.heap header ∧
    CodesRep run.heap (global_large I b) run.value.2 es ∧
    Extension H run.heap ∧ run.heap.next<2^(globalWidth I b) ∧
    run.heap.allocatedWords≤H.allocatedWords+3*(Bridge.vertices I).length+12 ∧
    run.bitOperations≤34000000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  let ready : Ready I b H header ptr c:=⟨head,e,es,codes,generated⟩
  have fields:=measured_candidate_fields I (buildCache I).value c e (by
    rw [←candidates_bits_value,←CandidateArena.reference_bits I (buildCache I).value c];exact generated)
  exact ⟨consume_matrix I b fit H header ptr refs c pad neg ready room e es codes fields dim D rep,
    consume_header I b fit H header ptr refs _ dim c pad neg ready room,
    consume_tail I b fit H header ptr refs _ dim c pad neg ready room e es codes,
    consume_extension I b fit H header ptr refs _ dim c pad neg ready room,
    consume_capacity I b fit H header ptr refs _ dim c pad neg ready room,
    consume_words I b fit H header ptr refs _ dim c pad neg ready room,
    consume_cost I b fit H header ptr refs _ dim (canonical_size I) c pad neg ready room⟩

end StoredPreparation
end Ohlc
