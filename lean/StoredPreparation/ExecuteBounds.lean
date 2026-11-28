import StoredPreparation.Execute

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

theorem prepared_count (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (CandidateArena.prepareStored I b fit c).state.remaining≤1401*(N I+1)^3 := by
  rw [(CandidateArena.prepareStored I b fit c).count_eq,CandidateArena.reference_bits I (buildCache I).value c]
  exact actual_candidate_count I (buildCache I).value c

theorem prepared_dimension (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (CandidateArena.prepareStored I b fit c).packet.count.val≤32*(N I+1)^2 := by
  rw [(CandidateArena.prepareStored I b fit c).vertex_count]
  exact canonical_size I

theorem execute_raw_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let p:=CandidateArena.prepareStored I b fit c
    (execute I b fit c pad neg).2≤p.cost+32*fee (globalWidth I b)+
      p.state.remaining*(34000000000000*(N I+1)^2*(combinedWidth I b)^2+24*fee (globalWidth I b))+4*fee (globalWidth I b) :=
  run_cost I b fit _ (CandidateArena.prepareStored I b fit c).dimension c pad neg
    (prepared_dimension I b fit c) (CandidateArena.prepareStored I b fit c).state.remaining
    (fromPrepared I b fit c (CandidateArena.prepareStored I b fit c)) (Nat.le_refl _)
    ((CandidateArena.prepareStored I b fit c).cost+32*fee (globalWidth I b))

theorem execute_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let p:=CandidateArena.prepareStored I b fit c
  let A:=N I+1
  let L:=combinedWidth I b
  have count:=prepared_count I b fit c
  change p.state.remaining≤1401*(N I+1)^3 at count
  have front:=p.charge
  have raw:=execute_raw_cost I b fit c pad neg
  have looping:=Nat.mul_le_mul_right (34000000000000*A^2*L^2) count
  have loopEq : (1401*A^3)*(34000000000000*A^2*L^2)=47634000000000000*A^5*L^2:=by
    have h:=congrArg (fun x=>x*L^2) (monomial_product 3 2 1401 34000000000000 A)
    simpa only [Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] using h
  rw [loopEq] at looping
  have control:=Nat.mul_le_mul count (Nat.mul_le_mul_left 24 (global_fee_linear I b))
  have controlEq : (1401*A^3)*(24*(16000000*L^2))=537984000000*A^3*L^2:=by
    calc
      _=(1401*24*16000000)*A^3*L^2:=by ac_rfl
      _=_:=rfl
  change _≤(1401*A^3)*(24*(16000000*L^2)) at control
  rw [controlEq] at control
  have front5:=Nat.mul_le_mul_right (L^2) (raise_degree (show 0<A by dsimp [A];omega) 400000000000000 4 5 (by decide))
  have control5:=Nat.mul_le_mul_right (L^2) (raise_degree (show 0<A by dsimp [A];omega) 537984000000 3 5 (by decide))
  have fixed:=Nat.mul_le_mul_left 36 (global_fee_linear I b)
  have one : 1≤A^5:=Nat.one_le_pow _ _ (by dsimp [A];omega)
  have fixed5:=Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 576000000 one)
  dsimp only [p,A,L] at raw front looping control front5 control5 fixed5 one
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.mul_one] at raw front looping control front5 control5 fixed fixed5 ⊢
  omega

theorem execute_next_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).1.heap.next≤6203*(N I+1)^3 := by
  let p:=CandidateArena.prepareStored I b fit c
  have raw:=run_next_bound I b fit _ p.dimension c pad neg p.state.remaining
    (fromPrepared I b fit c p) (Nat.le_refl _) (p.cost+32*fee (globalWidth I b))
  have count:=prepared_count I b fit c
  change p.state.remaining≤1401*(N I+1)^3 at count
  have bound:=p.next_le
  change (execute I b fit c pad neg).1.heap.next≤p.state.heap.next+3*p.state.remaining at raw
  omega

theorem execute_words (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (execute I b fit c pad neg).1.heap.allocatedWords≤170000*(N I+1)^5 := by
  let p:=CandidateArena.prepareStored I b fit c
  have raw:=run_words I b fit _ p.dimension c pad neg p.state.remaining
    (fromPrepared I b fit c p) (Nat.le_refl _) (p.cost+32*fee (globalWidth I b))
  have count:=prepared_count I b fit c
  change p.state.remaining≤1401*(N I+1)^3 at count
  have size:=prepared_dimension I b fit c
  change p.packet.count.val≤32*(N I+1)^2 at size
  have old:=p.words_le
  have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
  have factor : 3*p.packet.count.val+12≤108*(N I+1)^2:=by omega
  have prod:=Nat.mul_le_mul count factor
  have eq : (1401*(N I+1)^3)*(108*(N I+1)^2)=151308*(N I+1)^5:=by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using monomial_product 3 2 1401 108 (N I+1)
  rw [eq] at prod
  have raise:=raise_degree (show 0<N I+1 by omega) 18000 3 5 (by decide)
  change (execute I b fit c pad neg).1.heap.allocatedWords≤p.state.heap.allocatedWords+p.state.remaining*(3*p.packet.count.val+12) at raw
  omega

/-- Gate 2 root: closed stored producer/consumer loop, not the hybrid evaluator. -/
theorem stored_loop_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let dim:=global_dimension I b (Bridge.vertices I).length (canonical_size I)
    let out:=execute I b fit c pad neg
    PairRep out.1.heap out.1.refs dim
      (GraphBit.scatterPreparation I b (buildCache I).value c pad neg (Bridge.vertices I) rfl).value ∧
    out.1.ptr=zeroWord (globalWidth I b) ∧ out.1.remaining=0 ∧
    HeaderReady I b out.1.heap out.1.header ∧
    out.1.heap.next≤6203*(N I+1)^3 ∧ out.1.heap.allocatedWords≤170000*(N I+1)^5 ∧
    out.2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  have sem:=execute_semantics I b fit c pad neg (global_dimension I b (Bridge.vertices I).length (canonical_size I))
  exact ⟨sem.1,sem.2.1,sem.2.2,(execute I b fit c pad neg).1.head,
    execute_next_bound I b fit c pad neg,execute_words I b fit c pad neg,execute_cost I b fit c pad neg⟩

end StoredPreparation
end Ohlc
