import StoredPreparation.Prepare

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem prepare_next (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (prepare I b fit c pad neg).heap.next≤6300*(N I+1)^3 := by
  have old:=execute_next_bound I b fit c pad neg
  have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  dsimp only [prepare]
  rw [assemble_next,ranks_next]
  omega

theorem prepare_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (prepare I b fit c pad neg).heap.allocatedWords≤171000*(N I+1)^5 := by
  have old:=execute_words I b fit c pad neg
  have size:=canonical_size I
  have one : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  have raise:=raise_degree (show 0<N I+1 by omega) 64 2 5 (by decide)
  dsimp only [prepare]
  rw [assemble_words,ranks_words]
  omega

theorem prepare_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (prepare I b fit c pad neg).bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let s:=(execute I b fit c pad neg).1
  let room : s.heap.next+2<2^(globalWidth I b):=by have h:=execution_room I b fit c pad neg;change s.heap.next+3<_ at h;omega
  let rs:=ranks I b fit s.heap s.header s.head room
  have first:=execute_cost I b fit c pad neg
  have rank:=ranks_cost I b fit s.heap s.header s.head room
  have last:=assemble_cost I b rs.heap s.header s.refs rs.value c pad neg
    (by dsimp only [rs];rw [ranks_next];exact execution_room I b fit c pad neg)
  have rise:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (raise_degree (show 0<N I+1 by omega) 600000000000 4 5 (by decide))
  have fixed:=Nat.mul_le_mul_left 141 (global_fee_linear I b)
  have one : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  have fixed5:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 2256000000 one)
  change rs.bitOperations≤_ at rank
  dsimp only [prepare]
  change (execute I b fit c pad neg).2+rs.bitOperations+
    (assemble I b rs.heap s.header s.refs rs.value c pad neg _).bitOperations+32*fee (globalWidth I b)≤_
  simp only [Nat.mul_assoc] at first rank last rise fixed fixed5 ⊢
  omega

theorem prepare_allocated_bits (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (prepare I b fit c pad neg).heap.allocatedWords*globalWidth I b≤13680000*(N I+1)^5*combinedWidth I b := by
  have h:=Nat.mul_le_mul (prepare_words I b fit c pad neg) (global_width_linear I b)
  have eq : (171000*(N I+1)^5)*(80*combinedWidth I b)=13680000*(N I+1)^5*combinedWidth I b:=by
    calc
      _=(171000*80)*(N I+1)^5*combinedWidth I b:=by ac_rfl
      _=_:=rfl
  rw [eq] at h
  exact h

theorem prepare_result_live (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (prepare I b fit c pad neg).value.val<(prepare I b fit c pad neg).heap.next := by
  obtain ⟨f,node,rest⟩:=prepare_rep I b fit c pad neg
  exact node.live

/-- No extra frontend, decoded cache, typed candidates, or global storage
    adequacy premise occurs in this preparation-only root. -/
theorem complete_preparation_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let out:=prepare I b fit c pad neg
    RepresentsQuery I b c pad neg out.heap out.value (queryPreparation I (buildCache I).value c pad neg).value ∧
    out.value.val<out.heap.next ∧ out.heap.next≤6300*(N I+1)^3 ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤171000*(N I+1)^5 ∧
    out.heap.allocatedWords*globalWidth I b≤13680000*(N I+1)^5*combinedWidth I b ∧
    (∀a : Address (globalWidth I b),decodeAddress (globalWidth I b) (encodeAddress a).1 (encodeAddress a).2=some a ∧
      natWidth (encodeAddress a).1+natWidth (encodeAddress a).2≤160*combinedWidth I b) ∧
    out.bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have next:=prepare_next I b fit c pad neg
  have cap:=global_cubic_capacity I b
  exact ⟨prepare_rep I b fit c pad neg,prepare_result_live I b fit c pad neg,next,by omega,
    prepare_words I b fit c pad neg,prepare_allocated_bits I b fit c pad neg,
    fun a=>⟨decode_encode_address a,Nat.le_trans (address_width (global_width_positive I b) a)
      (by have h:=global_width_linear I b;omega)⟩,prepare_cost I b fit c pad neg⟩

end StoredPreparation
end Ohlc
