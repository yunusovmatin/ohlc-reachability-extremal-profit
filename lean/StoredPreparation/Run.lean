import StoredPreparation.State

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

def run (I : Instance) (b : Nat) (fit : InputFits I b) (n : Nat) (dim : Dimension (globalWidth I b) n)
    (c : Component) (pad neg : Bool) (k : Nat) (s : State I b c) (cost : Nat) :
    State I b c × Nat :=
  Loop.counted (tick I b fit n dim c pad neg) (4*fee (globalWidth I b)) (8*fee (globalWidth I b)) k s cost

section Run
variable (I : Instance) (b : Nat) (fit : InputFits I b) (n : Nat) (dim : Dimension (globalWidth I b) n)
  (c : Component) (pad neg : Bool)

theorem run_zero (s : State I b c) (cost : Nat) :
    run I b fit n dim c pad neg 0 s cost=(s,cost+4*fee (globalWidth I b)) := rfl

theorem run_succ (k : Nat) (s : State I b c) (cost : Nat) :
    run I b fit n dim c pad neg (k+1) s cost=
      run I b fit n dim c pad neg k (tick I b fit n dim c pad neg s).1
        (cost+(tick I b fit n dim c pad neg s).2+8*fee (globalWidth I b)) := by
  apply Prod.ext
  · exact Loop.counted_succ_state (tick I b fit n dim c pad neg) (4*fee (globalWidth I b))
      (8*fee (globalWidth I b)) k s cost
  · exact Loop.counted_succ_cost (tick I b fit n dim c pad neg) (4*fee (globalWidth I b))
      (8*fee (globalWidth I b)) k s cost

theorem run_remaining (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    (run I b fit n dim c pad neg k s cost).1.remaining=s.remaining-k := by
  induction k generalizing s cost with
  | zero=>rfl
  | succ k ih=>
    rw [run_succ I b fit n dim c pad neg k s cost]
    have nb : k≤(tick I b fit n dim c pad neg s).1.remaining:=by
      rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega
    rw [ih _ nb _,tick_remaining I b fit n dim c pad neg s (by omega)]
    omega

theorem run_header (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    (run I b fit n dim c pad neg k s cost).1.header=s.header := by
  induction k generalizing s cost with
  | zero=>rfl
  | succ k ih=>
    have nb : k≤(tick I b fit n dim c pad neg s).1.remaining:=by
      rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega
    rw [run_succ I b fit n dim c pad neg k s cost,ih _ nb _,tick_header I b fit n dim c pad neg s (by omega)]

theorem run_extension (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    Extension s.heap (run I b fit n dim c pad neg k s cost).1.heap := by
  induction k generalizing s cost with
  | zero=>exact extension_refl s.heap
  | succ k ih=>
    rw [run_succ I b fit n dim c pad neg k s cost]
    exact extension_trans (tick_extension I b fit n dim c pad neg s (by omega))
      (ih _ (by rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega) _)

theorem run_next_bound (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    (run I b fit n dim c pad neg k s cost).1.heap.next≤s.heap.next+3*k := by
  induction k generalizing s cost with
  | zero=>simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero];exact Nat.le_refl _
  | succ k ih=>
    have first:=tick_next I b fit n dim c pad neg s (show 0<s.remaining by omega)
    rw [run_succ I b fit n dim c pad neg k s cost]
    have rest:=ih (tick I b fit n dim c pad neg s).1 (by rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega)
      (cost+(tick I b fit n dim c pad neg s).2+8*fee (globalWidth I b))
    simp only [Nat.mul_add,Nat.mul_one] at *
    omega

theorem run_words (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    (run I b fit n dim c pad neg k s cost).1.heap.allocatedWords≤s.heap.allocatedWords+k*(3*n+12) := by
  induction k generalizing s cost with
  | zero=>simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero];exact Nat.le_refl _
  | succ k ih=>
    have first:=tick_words I b fit n dim c pad neg s (show 0<s.remaining by omega)
    rw [run_succ I b fit n dim c pad neg k s cost]
    have rest:=ih (tick I b fit n dim c pad neg s).1 (by rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega)
      (cost+(tick I b fit n dim c pad neg s).2+8*fee (globalWidth I b))
    simp only [Nat.add_mul,Nat.one_mul] at *
    omega

theorem run_cost (size : n≤32*(N I+1)^2) (k : Nat) (s : State I b c) (bound : k≤s.remaining) (cost : Nat) :
    (run I b fit n dim c pad neg k s cost).2≤cost+
      k*(34000000000000*(N I+1)^2*(combinedWidth I b)^2+24*fee (globalWidth I b))+4*fee (globalWidth I b) := by
  induction k generalizing s cost with
  | zero=>simp only [Nat.zero_mul,Nat.mul_zero,Nat.add_zero];exact Nat.le_refl _
  | succ k ih=>
    have first:=tick_cost I b fit n dim c pad neg s (show 0<s.remaining by omega) size
    rw [run_succ I b fit n dim c pad neg k s cost]
    have rest:=ih (tick I b fit n dim c pad neg s).1 (by rw [tick_remaining I b fit n dim c pad neg s (by omega)];omega)
      (cost+(tick I b fit n dim c pad neg s).2+8*fee (globalWidth I b))
    simp only [Nat.add_mul,Nat.one_mul,Nat.add_assoc] at *
    omega

end Run

theorem run_prefix (I : Instance) (b : Nat) (fit : InputFits I b)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) (c : Component) (pad neg : Bool)
    (pref suffix : List Code) (s : State I b c) (bound : pref.length≤s.remaining) (cost : Nat)
    (D : Scatter.Matrices (Bridge.vertices I).length) (matrices : PairRep s.heap s.refs dim D)
    (codes : CodesRep s.heap (global_large I b) s.ptr (pref++suffix)) :
    PairRep (run I b fit (Bridge.vertices I).length dim c pad neg pref.length s cost).1.heap
      (run I b fit (Bridge.vertices I).length dim c pad neg pref.length s cost).1.refs dim
      (GraphBit.scatterLoop I b (buildCache I).value c pad neg (Bridge.vertices I) rfl pref D).value ∧
    CodesRep (run I b fit (Bridge.vertices I).length dim c pad neg pref.length s cost).1.heap (global_large I b)
      (run I b fit (Bridge.vertices I).length dim c pad neg pref.length s cost).1.ptr suffix := by
  induction pref generalizing s cost D with
  | nil=>exact ⟨matrices,codes⟩
  | cons e pref ih=>
    have positive : 0<s.remaining:=by simp only [List.length_cons] at bound;omega
    let moved:=tick I b fit (Bridge.vertices I).length dim c pad neg s
    have headCodes : CodesRep s.heap (global_large I b) s.ptr (e::(pref++suffix)):=codes
    have after:=tick_matrix I b fit dim c pad neg s positive e _ headCodes D matrices
    have tail:=tick_tail I b fit (Bridge.vertices I).length dim c pad neg s positive e _ headCodes
    have nextBound : pref.length≤moved.1.remaining:=by
      have eq:=tick_remaining I b fit (Bridge.vertices I).length dim c pad neg s positive
      change moved.1.remaining=s.remaining-1 at eq
      simp only [List.length_cons] at bound;omega
    have rest:=ih moved.1 nextBound (cost+moved.2+8*fee (globalWidth I b))
      (GraphBit.scatterStep I b (buildCache I).value c pad neg (Bridge.vertices I) rfl D e).value after tail
    rw [show (e::pref).length=pref.length+1 from rfl]
    rw [run_succ I b fit (Bridge.vertices I).length dim c pad neg pref.length s cost]
    exact rest

end StoredPreparation
end Ohlc
