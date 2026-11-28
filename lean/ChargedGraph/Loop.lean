import ChargedGraph.Consumer
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes

/-- The consumer and the tick take the same runtime width. The proof of
    equality to the old move is erased before the loop is executed. -/
def tickCached (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (s : StoredPreparation.State I b c) : StoredPreparation.State I b c × Nat :=
  if positive : 0<s.remaining then
    let ready := state_ready s positive
    let room := state_room s positive
    let moved := consumeCached I b fit w same s.heap s.header s.ptr s.refs dim c pad neg ready room
    have eq : moved=consume I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room :=
      consume_cached_exact I b fit w same s.heap s.header s.ptr s.refs dim c pad neg ready room
    let next : StoredPreparation.State I b c := ⟨moved.heap,s.header,moved.value.2,moved.value.1,s.remaining-1,
      by
        have bound := consume_next_bound I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room
        rw [←eq] at bound
        have old := s.capacity
        change moved.heap.next+3*(s.remaining-1)<2^(globalWidth I b)
        omega,
      by rw [eq]; exact consume_header I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room,
      by
        obtain ⟨es,len,rep,all⟩ := s.codes
        cases es with
        | nil => simp only [List.length_nil] at len; omega
        | cons e es =>
          rw [eq]
          exact ⟨es,by simp only [List.length_cons] at len;omega,
            consume_tail I b fit s.heap s.header s.ptr s.refs n dim c pad neg ready room e es rep,
            fun x mem => all x (List.mem_cons_of_mem e mem)⟩⟩
    (next,moved.bitOperations+16*fee w)
  else (s,4*fee w)

theorem tick_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (s : StoredPreparation.State I b c) :
    tickCached I b fit w same n dim c pad neg s=StoredPreparation.tick I b fit n dim c pad neg s := by
  subst w
  unfold tickCached StoredPreparation.tick
  split <;> rfl

def runCached (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (k : Nat) (s : StoredPreparation.State I b c) (prior : Nat) :
    StoredPreparation.State I b c × Nat :=
  Loop.counted (tickCached I b fit w same n dim c pad neg) (4*fee w) (8*fee w) k s prior

theorem run_cached_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (k : Nat) (s : StoredPreparation.State I b c) (prior : Nat) :
    runCached I b fit w same n dim c pad neg k s prior=StoredPreparation.run I b fit n dim c pad neg k s prior := by
  subst w
  unfold runCached StoredPreparation.run
  have step := funext (tick_cached_exact I b fit _ rfl n dim c pad neg)
  rw [step]

theorem run_cached_bounds (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b)
    (n : Nat) (dim : Dimension (globalWidth I b) n) (c : Component) (pad neg : Bool)
    (k : Nat) (s : StoredPreparation.State I b c) (prior : Nat)
    (fuel : k≤s.remaining) (size : n≤32*(N I+1)^2) :
    let r := runCached I b fit w same n dim c pad neg k s prior
    r.1.remaining=s.remaining-k ∧ Extension s.heap r.1.heap ∧
      r.1.heap.allocatedWords≤s.heap.allocatedWords+k*(3*n+12) ∧
      r.2≤prior+k*(34000000000000*(N I+1)^2*(combinedWidth I b)^2+24*fee w)+4*fee w := by
  subst w
  dsimp only
  rw [run_cached_exact]
  exact ⟨run_remaining I b fit n dim c pad neg k s fuel prior,
    run_extension I b fit n dim c pad neg k s fuel prior,
    run_words I b fit n dim c pad neg k s fuel prior,
    run_cost I b fit n dim c pad neg size k s fuel prior⟩

end Ohlc.ChargedGraph


