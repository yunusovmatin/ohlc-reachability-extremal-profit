import SingleQuery.Width
set_option autoImplicit false
namespace Ohlc.SingleQuery
open Storage Bit Arena Weighted Tropical StoredNodes StoredPreparation

/-- Replace the width calculation used by the outer tick fee by a charged
    configuration call. The inherited consume operation is still audited separately. -/
def tickWithMeasuredWidth (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (s : StoredPreparation.State I b c) : (StoredPreparation.State I b c × Nat) × Nat :=
  let q := configuration I b
  if positive : 0<s.remaining then
    let ready := state_ready s positive
    let room := state_room s positive
    let moved := consume I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room
    let next : StoredPreparation.State I b c := ⟨moved.heap,s.header,moved.value.2,moved.value.1,s.remaining-1,
      by
        have bound:=consume_next_bound I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room
        change moved.heap.next≤s.heap.next+3 at bound
        have old:=s.capacity
        change moved.heap.next+3*(s.remaining-1)<2^(globalWidth I b)
        omega,
      consume_header I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room,
      by
        obtain ⟨es,len,rep,all⟩:=s.codes
        cases es with
        | nil=>simp only [List.length_nil] at len;omega
        | cons e es=>
          exact ⟨es,by simp only [List.length_cons] at len;omega,
            consume_tail I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room e es rep,
            fun x hx=>all x (List.mem_cons_of_mem e hx)⟩⟩
    ((next,moved.bitOperations+16*fee q.value),q.bitOperations)
  else ((s,4*fee q.value),q.bitOperations)

theorem tick_width_value (I : Instance) (b : Nat) (fit : InputFits I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool) (s : StoredPreparation.State I b c) :
    (tickWithMeasuredWidth I b fit n dim c pad neg s).1=StoredPreparation.tick I b fit n dim c pad neg s := by
  unfold tickWithMeasuredWidth StoredPreparation.tick
  dsimp only
  rw [configuration_value]
  split <;> rfl

end Ohlc.SingleQuery



