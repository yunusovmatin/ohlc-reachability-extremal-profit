import ChargedProducer.Entry
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ChargedProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena StoredPreparation StoredNodes ChargedGraph

theorem installed_observation (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b) :
    let input := observeCached I b fit w same
    let stage := startCached I b fit w same
    let cache := cacheCached I b fit w same
    (countCached I w).value=N I ∧
    (countCached I w).bitOperations=(3*N I+2)*fee w ∧
    PricesRep input.heap (global_large I b) input.value.1 (observedPrices I.bars) ∧
    input.value.2=I.globalHigh ∧ input.heap.allocatedWords=20*N I ∧
    input.bitOperations≤(223*N I+22)*fee w ∧
    stage.result.value.data=originalParameters I ∧
    Extension input.heap cache.heap ∧
    PricesRep cache.heap (global_large I b) input.value.1 (observedPrices I.bars) := by
  dsimp only
  have c := count_input_cost w I.bars
  have v := count_input_value w I.bars
  obtain ⟨cost,words⟩ := observe_cached_bound I b fit w same
  refine ⟨v,c,?_,?_,words,cost,(startCached I b fit w same).data_eq,?_,?_⟩
  · rw [observe_cached_exact]; exact observed_input_rep I b fit
  · rw [observe_cached_exact]; exact observed_input_high I b fit
  · rw [observe_cached_exact,cache_cached_exact]; exact cache_extends_input I b fit
  · rw [observe_cached_exact,cache_cached_exact]; exact cache_preserves_input I b fit

theorem observed_tape (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (w : Nat) (same : w=globalWidth I b) :
    let p := prepareObserved I b fit c w same
    CodesRep p.state.heap (global_large I b) p.state.ptr (CandidateArena.reference I c) ∧
    p.state.remaining=(CandidateArena.reference I c).length ∧
    p.state.remaining≤1401*(N I+1)^3 ∧ p.state.heap.next≤2000*(N I+1)^3 ∧
    p.state.heap.allocatedWords≤18000*(N I+1)^3 ∧
    p.state.heap.allocatedWords=(executeCanonical I b fit).heap.allocatedWords+
      11*p.state.remaining+4*p.packet.count.val+6 := by
  dsimp only
  let p := prepareObserved I b fit c w same
  refine ⟨p.codes,p.count_eq,?_,p.next_le,p.words_le,?_⟩
  · rw [prepare_observed_exact]; exact prepared_count I b fit c
  · exact p.words_eq.trans (by rw [p.count_eq])

theorem installed_loop_tape (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let p := prepareObserved I b fit c w same
    let s := fromPrepared I b fit c p
    let r := runCached I b fit w same p.packet.count.val p.dimension c pad neg s.remaining s 0
    r.1.remaining=0 ∧ Extension s.heap r.1.heap ∧
      r.1.heap.allocatedWords≤s.heap.allocatedWords+151308*(N I+1)^5 ∧
      r.2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  dsimp only
  simp only [prepare_observed_exact]
  exact prepared_loop_contract I b fit c pad neg w same

/-- Recorded construction cost for the installed, width-parametric code
    generator from a represented cache. The frontend is a separate stage. -/
theorem tape_generation_contract (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (same : w=globalWidth I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b))
    (rep : CacheRep I H (global_large I b) cache C)
    (room : H.next+(CandidateArena.reference I c).length<2^(globalWidth I b)) :
    let p := generateAt I b fit w same c C H cache rep room
    CodesRep p.result.heap (global_large I b) p.result.value.1 (CandidateArena.reference I c) ∧
    p.result.value.2.val=(CandidateArena.reference I c).length ∧
    Extension H p.result.heap ∧
    p.result.heap.next=H.next+(CandidateArena.reference I c).length ∧
    p.result.heap.allocatedWords=H.allocatedWords+11*(CandidateArena.reference I c).length ∧
    p.result.bitOperations≤300000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
  dsimp only
  let p := generateAt I b fit w same c C H cache rep room
  exact ⟨p.codes,p.count_eq,p.extended,p.next_eq,p.words_eq,p.charge⟩

end Ohlc.ChargedProducer
