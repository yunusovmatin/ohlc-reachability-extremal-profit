import ProvenancePass.Produce
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem seed_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (p : CandidateArena.StoredPrepared I b fit c) :
    let s := seed I b fit c p
    s.1.heap.next = p.state.heap.next+3 ∧
    s.1.heap.allocatedWords = p.state.heap.allocatedWords+4*p.packet.count.val+6 ∧
    s.2 ≤ p.cost+(20*p.packet.count.val+62)*fee (globalWidth I b) := by
  dsimp only [seed,initialiseOwners]
  refine ⟨initialise_next _ _ _,initialise_words _ _ _,?_⟩
  have h := initialise_cost p.state.heap p.dimension
    (show p.state.heap.next+3<2^(globalWidth I b) by have h := seed_room I b fit c p (count_bound I b fit c p); omega)
  simp only [Nat.add_mul] at h ⊢
  omega

theorem produce_allocation (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    let out := produce I b fit c pad neg
    out.1.heap.next≤9008*(N I+1)^3 ∧
    out.1.heap.allocatedWords≤310000*(N I+1)^5 := by
  let p := CandidateArena.prepareStored I b fit c
  let s := (seed I b fit c p).1
  let cost := (seed I b fit c p).2
  let A := N I+1
  have count := count_bound I b fit c p
  have size : p.packet.count.val≤32*A^2 := by rw [p.vertex_count]; exact CanonicalArena.canonical_size I
  have next := run_next_bound I b fit _ p.dimension c pad neg s.remaining s (Nat.le_refl _) cost
  have words := run_words I b fit _ p.dimension c pad neg s.remaining s (Nat.le_refl _) cost
  obtain ⟨sn,sw,_⟩ := seed_bound I b fit c p
  change s.heap.next=_ at sn
  change s.heap.allocatedWords=_ at sw
  have frontNext := p.next_le
  have frontWords := p.words_le
  have one3 : 1≤A^3 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  have k : s.remaining=p.state.remaining := rfl
  have factor : 6*p.packet.count.val+16≤208*A^2 := by omega
  have prod := Nat.mul_le_mul count factor
  have norm : (1401*A^3)*(208*A^2)=291408*A^5 := by
    simpa only [Nat.reduceMul,Nat.reduceAdd] using monomial_product 3 2 1401 208 A
  rw [norm] at prod
  have f3 := raise_degree (show 0<A by dsimp [A];omega) 18000 3 5 (by decide)
  have f2 := raise_degree (show 0<A by dsimp [A];omega) 134 2 5 (by decide)
  change (run I b fit _ p.dimension c pad neg s.remaining s cost).1.heap.next≤s.heap.next+5*s.remaining at next
  change (run I b fit _ p.dimension c pad neg s.remaining s cost).1.heap.allocatedWords≤
    s.heap.allocatedWords+s.remaining*(6*p.packet.count.val+16) at words
  change (run I b fit _ p.dimension c pad neg s.remaining s cost).1.heap.next≤9008*A^3 ∧ _
  constructor
  · dsimp only [A] at *
    omega
  · change (run I b fit _ p.dimension c pad neg s.remaining s cost).1.heap.allocatedWords≤310000*A^5
    have work : s.remaining*(6*p.packet.count.val+16)≤291408*A^5 := by rw [k]; exact prod
    dsimp only [A] at *
    omega

theorem allocated_words_fit (I : Instance) (b : Nat) :
    310000*(N I+1)^5<2^(globalWidth I b) := by
  have p := Nat.pow_le_pow_left (count_power_bound I) 5
  rw [←Nat.pow_mul] at p
  have mult := Nat.mul_le_mul (show 310000≤524288 by decide) p
  have pow : 524288*2^(countLog I*5)=2^(19+countLog I*5) := by rw [Nat.pow_add]
  rw [pow] at mult
  have lt : 19+countLog I*5<globalWidth I b := by simp only [globalWidth,combinedWidth]; omega
  exact Nat.lt_of_le_of_lt mult (Nat.pow_lt_pow_right (by decide : 1<2) lt)

theorem produce_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (produce I b fit c pad neg).2≤50000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let p := CandidateArena.prepareStored I b fit c
  let start := seed I b fit c p
  let A := N I+1
  let L := combinedWidth I b
  have size : p.packet.count.val≤32*A^2 := by rw [p.vertex_count]; exact CanonicalArena.canonical_size I
  have count : start.1.remaining≤1401*A^3 := count_bound I b fit c p
  have raw := run_cost I b fit _ p.dimension c pad neg size start.1.remaining start.1 (Nat.le_refl _) start.2
  change (produce I b fit c pad neg).2≤start.2+
    start.1.remaining*(35000000000000*A^2*L^2+32*fee (globalWidth I b))+4*fee (globalWidth I b) at raw
  have loop := Nat.mul_le_mul_right (35000000000000*A^2*L^2) count
  have loopEq : (1401*A^3)*(35000000000000*A^2*L^2)=49035000000000000*A^5*L^2 := by
    have h := congrArg (fun x=>x*L^2) (monomial_product 3 2 1401 35000000000000 A)
    simpa only [Nat.mul_assoc,Nat.reduceMul,Nat.reduceAdd] using h
  rw [loopEq] at loop
  have feeBound := global_fee_linear I b
  have control := Nat.mul_le_mul count (Nat.mul_le_mul_left 32 feeBound)
  have controlEq : (1401*A^3)*(32*(16000000*L^2))=717312000000*A^3*L^2 := by
    calc
      _=(1401*32*16000000)*A^3*L^2:=by ac_rfl
      _=_:=rfl
  change _≤(1401*A^3)*(32*(16000000*L^2)) at control
  rw [controlEq] at control
  have init := (seed_bound I b fit c p).2.2
  change start.2≤p.cost+(20*p.packet.count.val+62)*fee (globalWidth I b) at init
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp [A];omega)
  have initFactor : 20*p.packet.count.val+62≤702*A^2 := by omega
  have initScale := Nat.mul_le_mul initFactor feeBound
  have initEq : (702*A^2)*(16000000*L^2)=11232000000*A^2*L^2 := by
    calc
      _=(702*16000000)*A^2*L^2:=by ac_rfl
      _=_:=rfl
  change _≤(702*A^2)*(16000000*L^2) at initScale
  rw [initEq] at initScale
  have front := p.charge
  have a : 0<A := by dsimp [A];omega
  have front5 := Nat.mul_le_mul_right (L^2) (raise_degree a 400000000000000 4 5 (by decide))
  have control5 := Nat.mul_le_mul_right (L^2) (raise_degree a 717312000000 3 5 (by decide))
  have init5 := Nat.mul_le_mul_right (L^2) (raise_degree a 11232000000 2 5 (by decide))
  have fixed := Nat.mul_le_mul_left 4 feeBound
  have one : 1≤A^5 := Nat.one_le_pow _ _ a
  have fixed5 := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 64000000 one)
  dsimp only [A,L] at *
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at *
  omega

end Ohlc.ProvenancePass
