import ProvenancePass.Step

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace ProvenancePass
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
    (run I b fit n dim c pad neg k s cost).1.heap.next≤s.heap.next+5*k := by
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
    (run I b fit n dim c pad neg k s cost).1.heap.allocatedWords≤s.heap.allocatedWords+k*(6*n+16) := by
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
      k*(35000000000000*(N I+1)^2*(combinedWidth I b)^2+32*fee (globalWidth I b))+4*fee (globalWidth I b) := by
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

theorem traversed_append {q : Nat} {H : Heap q} {large : 12<2^q}
    {start mid last : Word q} {a b : Trail q}
    (first : Traversed H large start mid a) (second : Traversed H large mid last b) :
    Traversed H large start last (a++b) := by
  induction first with
  | nil _ => exact second
  | cons node dec _ ih => exact .cons node dec (ih second)

theorem run_prefix (I : Instance) (b : Nat) (fit : InputFits I b)
    (dim : Dimension (globalWidth I b) (Bridge.vertices I).length) (c : Component) (pad neg : Bool)
    (pref suffix : List Code) (s : State I b c) (bound : pref.length≤s.remaining) (cost : Nat)
    (D P : Scatter.Matrices (Bridge.vertices I).length) (num : PairRep s.heap s.refs dim D)
    (own : PairRep s.heap s.owners dim P) (past : Trail (globalWidth I b))
    (owned : Owned I b c pad neg s.heap past D P)
    (codes : CodesRep s.heap (global_large I b) s.ptr (pref++suffix)) :
    let result := (run I b fit _ dim c pad neg pref.length s cost).1
    let scores := (GraphBit.scatterLoop I b (buildCache I).value c pad neg (Bridge.vertices I) rfl pref D).value
    PairRep result.heap result.refs dim scores ∧
    CodesRep result.heap (global_large I b) result.ptr suffix ∧
    ∃ trail Q, Traversed result.heap (global_large I b) s.ptr result.ptr trail ∧
      trail.map Prod.snd = pref ∧
      PairRep result.heap result.owners dim Q ∧
      Owned I b c pad neg result.heap (past++trail) scores Q := by
  induction pref generalizing s cost D P past with
  | nil =>
    exact ⟨num,codes,[],P,.nil _,rfl,own,by simpa using owned⟩
  | cons e pref ih =>
    have positive : 0<s.remaining := by simp only [List.length_cons] at bound; omega
    let moved := tick I b fit _ dim c pad neg s
    let nextCost := cost+moved.2+8*fee (globalWidth I b)
    have headCodes : CodesRep s.heap (global_large I b) s.ptr (e::(pref++suffix)) := codes
    obtain ⟨numeric,first,Q,owners,valid⟩ :=
      tick_prefix I b fit dim c pad neg s positive e _ headCodes D P num own past owned
    have tail := tick_tail I b fit _ dim c pad neg s positive e _ headCodes
    have nextBound : pref.length≤moved.1.remaining := by
      have eq := tick_remaining I b fit _ dim c pad neg s positive
      change moved.1.remaining=s.remaining-1 at eq
      simp only [List.length_cons] at bound
      omega
    obtain ⟨final,rest,trail,R,walk,order,ownersFinal,validFinal⟩ :=
      ih moved.1 nextBound nextCost _ Q numeric owners (past++[(s.ptr,e)]) valid tail
    have ext := run_extension I b fit _ dim c pad neg pref.length moved.1 nextBound nextCost
    have walkAll := traversed_append (traversed_extension ext first) walk
    rw [show (e::pref).length=pref.length+1 from rfl,run_succ]
    refine ⟨final,rest,(s.ptr,e)::trail,R,walkAll,?_,ownersFinal,?_⟩
    · simp [order]
    · simpa only [List.append_assoc,List.singleton_append] using validFinal

end ProvenancePass
end Ohlc
