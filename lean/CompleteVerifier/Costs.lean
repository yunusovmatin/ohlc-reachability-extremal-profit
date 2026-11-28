import CompleteVerifier.Query
import CompleteVerifier.Output
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical
attribute [local irreducible] metadata storedNodeCheck scoreWork rootStored copyQuery Bridge.vertices

def scale (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) : Nat :=
  N I+1+(globalWidth I b+1)+x.words.size+1

theorem scale_positive (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    1≤scale I b x := by unfold scale; omega

theorem scale_fee (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    fee (parserWidth (globalWidth I b+1))≤524288*(scale I b x)^2 :=
  StoredKeys.fee_bound _ _ (by unfold scale; omega)

theorem scale_monomial (c k : Nat) (ks : k≤9) (s : Nat) (pos : 1≤s) :
    c*s^k≤c*s^9 := Nat.mul_le_mul_left _ (raise_pow pos ks)

theorem metadata_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) :
    (metadata I b fit id).bitOperations≤61000000000000000*(scale I b x)^9 := by
  let s := scale I b x
  have pos := scale_positive I b x
  have n : N I+1≤s := by unfold s scale; omega
  have w : combinedWidth I b≤s := Nat.le_trans (NodePass.original_word_covers_front I b)
    (by unfold s scale; omega)
  have q : fee (globalWidth I b)≤524288*s^2 :=
    Nat.le_trans (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left (show globalWidth I b+3≤parserWidth (globalWidth I b+1)+3 by unfold parserWidth; omega) 2))
      (scale_fee I b x)
  have prep := Nat.mul_le_mul (Nat.mul_le_mul_left 60000000000000000 (Nat.pow_le_pow_left n 5))
    (Nat.pow_le_pow_left w 2)
  rw [Nat.mul_assoc 60000000000000000 (s^5) (s^2), ←Nat.pow_add] at prep
  change _≤60000000000000000*s^7 at prep
  have work := metadata_cost I b fit id
  have p7 := raise_pow pos (show 7≤9 by decide)
  have p2 := raise_pow pos (show 2≤9 by decide)
  change s^7≤s^9 at p7
  change s^2≤s^9 at p2
  change _≤61000000000000000*s^9
  omega

theorem score_polynomial (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) :
    (scoreWork I b fit id).bitOperations≤90000000000000000*(scale I b x)^9 := by
  let s := scale I b x
  have n : N I+1≤s := by unfold s scale; omega
  have w : combinedWidth I b≤s := Nat.le_trans (NodePass.original_word_covers_front I b)
    (by unfold s scale; omega)
  have k : Total.ceilLog2 (I.params.K+1)≤combinedWidth I b := by unfold combinedWidth; omega
  have work := score_work_cost I b fit id
  unfold WitnessFinish.budgetFactor at work
  refine Nat.le_trans work (Nat.mul_le_mul_left _ ?_)
  have grow := Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left n 6) (Nat.le_trans k w)) (Nat.pow_le_pow_left w 2)
  have one : s=s^1 := (Nat.pow_one s).symm
  conv at grow => rhs; lhs; rhs; rw [one]
  rw [←Nat.pow_add,←Nat.pow_add] at grow
  exact grow

theorem root_at_bound (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (shape : QueryShape I (widened_large (global_large I b)) id a) (raw : Weight) :
    let large := widened_large (global_large I b)
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    (rootAt x base a.hdr backed space large (metadata I b fit id).value raw).bitOperations≤
      3000000000*(scale I b x)^9 := by
  dsimp only
  obtain ⟨rest,h⟩ := here
  let large := widened_large (global_large I b)
  let w := globalWidth I b+1
  let s := scale I b x
  let F := fee (parserWidth w)
  let backed := physically_backed (show ParsedHere large id x base a from ⟨rest,h⟩)
  let space := pool_space x trusted base _ backed
  let pool := copyQuery x base a.hdr backed space large
  have backed' : base+15+22*headerCount a.hdr≤x.words.size := backed
  have count : headerCount a.hdr≤x.words.size := by omega
  have cost := (copy_query_rep I large id x base a rest h shape backed space).2.2.2
  change pool.bitOperations≤(242*headerCount a.hdr+21)*fee w at cost
  have c := Nat.le_trans cost (Nat.mul_le_mul (show 242*headerCount a.hdr+21≤242*x.words.size+21 by omega) (parser_fee_mono w))
  have root := root_stored_cost pool.heap pool.value space large (metadata I b fit id).value.count.val a.hdr.stages.val
    (metadata I b fit id).value a.hdr.terminal raw
  change pool.bitOperations+_+32*F≤3000000000*s^9
  have combine : pool.bitOperations+(rootStored pool.heap pool.value space large (metadata I b fit id).value.count.val
      a.hdr.stages.val (metadata I b fit id).value a.hdr.terminal raw).bitOperations+32*F≤
        (242*x.words.size+16*w+3951)*F := by
    change _≤(16*w+3898)*F at root
    change _≤(242*x.words.size+21)*F at c
    simp only [Nat.add_mul,Nat.mul_assoc] at c root ⊢
    omega
  have coeff : 242*x.words.size+16*w+3951≤3951*s := by unfold s scale w; omega
  have bound := Nat.mul_le_mul coeff (scale_fee I b x)
  change _≤(3951*s)*(524288*s^2) at bound
  rw [Nat.mul_mul_mul_comm,show s*s^2=s^3 by rw [Nat.pow_succ s 2,Nat.mul_comm]] at bound
  have lift := raise_pow (scale_positive I b x) (show 3≤9 by decide)
  change s^3≤s^9 at lift
  exact Nat.le_trans combine (Nat.le_trans bound (by omega))

theorem query_one_cost (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a) :
    (queryOne I b fit id x trusted base a here).bitOperations≤10^18*(scale I b x)^9 := by
  obtain ⟨rest,parsed⟩ := here
  let s := scale I b x
  have m := metadata_polynomial I b fit id x
  have score := score_polynomial I b fit id x
  have f := scale_fee I b x
  have lift2 := raise_pow (scale_positive I b x) (show 2≤9 by decide)
  have lift7 := raise_pow (scale_positive I b x) (show 7≤9 by decide)
  change _≤61000000000000000*s^9 at m
  change _≤90000000000000000*s^9 at score
  change _≤524288*s^2 at f
  change s^2≤s^9 at lift2
  change s^7≤s^9 at lift7
  change _≤10^18*s^9
  unfold queryOne
  dsimp only
  split
  · rename_i gate
    have shape := (shape_gate_exact I b fit id a (query_header_facts _ id _ rest a parsed)).mp gate
    have checked := configured_node_pass_root I b fit id x trusted base a rest parsed shape
    dsimp only at checked
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,node,_⟩ := checked
    have root := root_at_bound I b fit id x trusted base a ⟨rest,parsed⟩ shape (scoreWork I b fit id).value
    dsimp only at root
    change _≤300000000000000000*s^7 at node
    change _≤3000000000*s^9 at root
    split <;> dsimp only <;> omega
  · dsimp only
    omega

end Ohlc.CompleteVerifier




