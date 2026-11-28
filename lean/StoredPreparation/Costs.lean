import StoredPreparation.Compile

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem seek_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (ready : HeaderReady I b H header) (x : Vertex) (xf : VertexFits (globalWidth I b) x) :
    (seek H (global_large I b) (getIndices H (global_large I b) header).value.count.val
      (getIndices H (global_large I b) header).value.vertices x (lookup_range I b H header ready x)).bitOperations≤
      (50*(Bridge.vertices I).length+12)*fee (globalWidth I b) := by
  have sp:=header_specs I b H header ready
  have size : (Bridge.vertices I).length<2^(globalWidth I b) := by
    have h:=(getIndices H (global_large I b) header).value.count.isLt
    rw [sp.1] at h;exact h
  have cost:=lookup_stored_cost H (global_large I b) (Bridge.vertices I)
    (getIndices H (global_large I b) header).value.vertices sp.2.2 x xf (canonical_fits I b fit) size
  change (lookupStored H (global_large I b) _ _ _).bitOperations+8*fee (globalWidth I b)≤_
  rw [sp.1]
  simp only [Nat.add_mul] at cost ⊢
  omega

theorem bounded_vertex_fits (I : Instance) (b : Nat) (v : Vertex)
    (bound : VertexBound (N I) (2^b) v) : VertexFits (globalWidth I b) v := by
  have idx:=global_index_capacity I b
  have magnitude : 2^b<2^(globalWidth I b):=Nat.pow_lt_pow_right (by decide : 1<2)
    (by have w:=global_width_covers_price I b;omega)
  cases v with
  | boundary i l=>
    cases l with
    | waiting=>exact ⟨by have h:=bound.1;dsimp [vertexIndex];omega,zero_word_fits _⟩
    | active h=>exact ⟨by have h:=bound.1;dsimp [vertexIndex];omega,Nat.lt_of_le_of_lt bound.2 magnitude⟩
  | postLoss i z=>exact ⟨by change i≤N I at bound;dsimp [vertexIndex];omega,zero_word_fits _⟩
  | terminal t=>exact ⟨by cases t <;> dsimp [vertexIndex] <;> omega,zero_word_fits _⟩

/-- Generated-code operands, including rejected candidates. No legal/allowed
    premise is used. This reuses the existing eager catalogue audit. -/
theorem checked_operands (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    VertexFits (globalWidth I b) (checked I b H header ptr c pad ready.1).value.1.origin ∧
    VertexFits (globalWidth I b) (checked I b H header ptr c pad ready.1).value.1.destination ∧
    Fits (globalWidth I b) (.finite (Bridge.sign neg (checked I b H header ptr c pad ready.1).value.1.gain)) ∧
    natWidth (checked I b H header ptr c pad ready.1).value.1.units≤globalWidth I b := by
  obtain ⟨e,es,codes,generated⟩:=ready.2
  have value:=(checked_value I b H header ptr c pad ready.1 e es codes).1
  have fields:=measured_candidate_fields I (buildCache I).value c e (by
    rw [←candidates_bits_value,←CandidateArena.reference_bits I (buildCache I).value c];exact generated)
  have sourceFits:=bounded_vertex_fits I b _ (source_bound I b fit e fields)
  have targetFits:=bounded_vertex_fits I b _ (target_bound I b fit e fields)
  refine ⟨?_,?_,checked_signed_fits I b fit H header ptr c pad neg ready,?_⟩
  · rw [value,evaluate_bits_value,(edge_fields I (buildCache I).value c pad e).1];exact sourceFits
  · rw [value,evaluate_bits_value,(edge_fields I (buildCache I).value c pad e).2.1];exact targetFits
  · rw [value,evaluate_bits_value,(edge_fields I (buildCache I).value c pad e).2.2.1]
    exact Nat.le_trans (resource_width I b e) (StoredEager.word_budget_global I b).1

theorem compile_raw_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    (compilePacket I b fit H header ptr c pad neg ready).bitOperations≤
      32000000000000*(N I+1)*(combinedWidth I b)^2+
      (100*(Bridge.vertices I).length+138)*fee (globalWidth I b) := by
  have checker:=checked_cost I b fit H header ptr c pad ready
  have operands:=checked_operands I b fit H header ptr c pad neg ready
  have s:=seek_cost I b fit H header ready.1 _ operands.1
  have t:=seek_cost I b fit H header ready.1 _ operands.2.1
  unfold compilePacket
  dsimp only
  split
  · dsimp only [signBits,encodeIntegerBits]
    rw [get_indices_cost]
    simp only [Nat.add_mul,Nat.mul_assoc] at checker s t ⊢
    omega
  · rw [get_indices_cost]
    simp only [Nat.add_mul] at checker ⊢
    omega

theorem compile_cost (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    (compilePacket I b fit H header ptr c pad neg ready).bitOperations≤
      33000000000000*(N I+1)^2*(combinedWidth I b)^2 := by
  have raw:=compile_raw_cost I b fit H header ptr c pad neg ready
  have n:=canonical_size I
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have grow : N I+1≤(N I+1)^2:=by
    simpa only [Nat.pow_one] using
      (Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide))
  have factor : 100*(Bridge.vertices I).length+138≤3338*(N I+1)^2:=by omega
  have scaled:=Nat.mul_le_mul factor (global_fee_linear I b)
  have normal : (3338*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=
      53408000000*(N I+1)^2*(combinedWidth I b)^2:=by
    calc
      _=(3338*16000000)*(N I+1)^2*(combinedWidth I b)^2:=by ac_rfl
      _=_:=rfl
  rw [normal] at scaled
  have first:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 32000000000000 grow)
  simp only [Nat.mul_assoc] at raw scaled first ⊢
  omega

theorem compiled_record_width (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (header ptr : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (ready : Ready I b H header ptr c) :
    let out:=(compilePacket I b fit H header ptr c pad neg ready).value
    natWidth out.packet.opcode.val+natWidth out.packet.row.val+natWidth out.packet.col.val+
      natWidth out.packet.tag.val+natWidth out.packet.payload.val+natWidth out.packet.reserved.val+
      natWidth out.next.val+natWidth out.count.val≤8*globalWidth I b := by
  have out:=packet_words_bounded (global_width_positive I b)
    (compilePacket I b fit H header ptr c pad neg ready).value.packet
  have next:=word_width (global_width_positive I b) (compilePacket I b fit H header ptr c pad neg ready).value.next
  have count:=word_width (global_width_positive I b) (compilePacket I b fit H header ptr c pad neg ready).value.count
  dsimp only
  omega

end StoredPreparation
end Ohlc
