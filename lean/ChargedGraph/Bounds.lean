import ChargedGraph.Entry
import ChargedGraph.Observation
set_option autoImplicit false
namespace Ohlc.ChargedGraph
open Weighted Tropical Preparation Arithmetic Total Bit GraphBit Storage Arena CanonicalArena StoredPreparation StoredNodes CompleteVerifier GuardedVerifier

theorem prepared_loop_contract (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let p := CandidateArena.prepareStored I b fit c
    let s := fromPrepared I b fit c p
    let r := runCached I b fit w same p.packet.count.val p.dimension c pad neg s.remaining s 0
    r.1.remaining=0 ∧ Extension s.heap r.1.heap ∧
      r.1.heap.allocatedWords≤s.heap.allocatedWords+151308*(N I+1)^5 ∧
      r.2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  dsimp only
  let p := CandidateArena.prepareStored I b fit c
  let s := fromPrepared I b fit c p
  have cnt : s.remaining≤1401*(N I+1)^3 := prepared_count I b fit c
  have size := prepared_dimension I b fit c
  have r := run_cached_bounds I b fit w same p.packet.count.val p.dimension c pad neg
    s.remaining s 0 (Nat.le_refl _) size
  let A := N I+1
  let L := combinedWidth I b
  have one : 1≤A^2 := Nat.one_le_pow _ _ (by unfold A;omega)
  have five : 1≤A^5 := Nat.one_le_pow _ _ (by unfold A;omega)
  have dim : 3*p.packet.count.val+12≤108*A^2 := by change p.packet.count.val≤32*A^2 at size;omega
  have wordBound := Nat.mul_le_mul cnt dim
  have wordNorm : (1401*A^3)*(108*A^2)=151308*A^5 := by
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add]
  rw [wordNorm] at wordBound
  have f : fee w≤16000000*L^2 := by rw [same];exact global_fee_linear I b
  have term : 34000000000000*A^2*L^2+24*fee w≤35000000000000*A^2*L^2 := by
    have g := Nat.mul_le_mul_right (L^2) one
    simp only [Nat.one_mul] at g
    simp only [Nat.mul_assoc] at f ⊢
    omega
  have main := Nat.mul_le_mul cnt term
  have norm : (1401*A^3)*(35000000000000*A^2*L^2)=49035000000000000*A^5*L^2 := by
    rw [←Nat.mul_assoc,Nat.mul_mul_mul_comm,←Nat.pow_add]
  rw [norm] at main
  have unit := Nat.mul_le_mul_right (L^2) five
  simp only [Nat.one_mul] at unit
  obtain ⟨remaining,ext,words,work⟩ := r
  refine ⟨by simpa only [Nat.sub_self] using remaining,ext,?_,?_⟩
  · exact Nat.le_trans words (Nat.add_le_add_left wordBound _)
  · change (runCached I b fit w same p.packet.count.val p.dimension c pad neg s.remaining s 0).2≤50000000000000000*A^5*L^2
    have eq := Nat.add_le_add_right main (4*fee w)
    have total := Nat.le_trans work (by simpa only [Nat.zero_add] using eq)
    simp only [Nat.mul_assoc] at total f ⊢
    omega

/-- Full ordered traversal of the actual producer's tape. The producer's
    counter and its extra runtime width evaluations are separate obligations. -/
theorem execute_cached_tape (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let out := executeCached I b fit c pad neg w same
    let dim := global_dimension I b (Bridge.vertices I).length (canonical_size I)
    PairRep out.1.heap out.1.refs dim
      (GraphBit.scatterPreparation I b (buildCache I).value c pad neg (Bridge.vertices I) rfl).value ∧
    out.1.ptr=zeroWord (globalWidth I b) ∧ out.1.remaining=0 ∧
    HeaderReady I b out.1.heap out.1.header ∧
    out.1.heap.next≤6203*(N I+1)^3 ∧ out.1.heap.allocatedWords≤170000*(N I+1)^5 := by
  dsimp only
  rw [execute_cached_exact]
  have r := stored_loop_root I b fit c pad neg
  exact ⟨r.1,r.2.1,r.2.2.1,r.2.2.2.1,r.2.2.2.2.1,r.2.2.2.2.2.1⟩

/-- These are stored-result and counter facts. Full producer realisation is
    needed before the counter can be read as a preparation bit-cost bound. -/
theorem prepare_cached_record_bounds (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (w : Nat) (same : w=globalWidth I b) :
    let out := prepareCached I b fit c pad neg w same
    out.value.val<out.heap.next ∧
    out.bitOperations≤60000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  dsimp only
  rw [prepare_cached_exact]
  exact ⟨prepare_result_live I b fit c pad neg,prepare_cost I b fit c pad neg⟩

theorem metadata_cached_counter (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (id : Fin 10) (w : Nat) (same : w=globalWidth I b) :
    (metadataCached I b fit id w same).bitOperations≤61000000000000000*(scale I b x)^9 := by
  rw [metadata_cached_exact]
  exact metadata_polynomial I b fit id x

end Ohlc.ChargedGraph
