import WitnessConstruction.Actual
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration
attribute [local irreducible] ProvenancePass.complete fromResult

theorem size_poly (n A : Nat) (a : 0<A) (size : n≤32*A^2) :
    28*n*n+46*n+155≤31000*A^4 ∧ 2*n+4+n*(2*n+6)+n+16≤2400*A^4 := by
  have nn := Nat.mul_le_mul size size
  have exp : (32*A^2)*(32*A^2)=1024*A^4 := by
    calc
      _=(32*32)*(A^2*A^2) := by ac_rfl
      _=_ := by rw [←Nat.pow_add]
  rw [exp] at nn
  have p := Nat.pow_le_pow_right a (show 2≤4 by decide)
  have one : 1≤A^4 := Nat.one_le_pow _ _ a
  simp only [Nat.mul_add,Nat.mul_assoc,Nat.mul_left_comm n 2 n] at *
  omega

theorem prefix_cost_algebra (A L n F R P : Nat) (a : 0<A)
    (poly : 28*n*n+46*n+155≤31000*A^4) (feeBound : F≤16000000*L^2)
    (base : R≤51000000000000000*A^5*L^2)
    (packBound : P≤600000000000*A^4*L^2+(28*n*n+46*n+143)*F) :
    R+P+12*F≤52000000000000000*A^5*L^2 := by
  have up : A^4≤A^5 := Nat.pow_le_pow_right a (by decide)
  have p := Nat.mul_le_mul poly feeBound
  have norm : (31000*A^4)*(16000000*L^2)=496000000000*A^4*L^2 := by
    calc
      _=(31000*16000000)*A^4*L^2 := by ac_rfl
      _=_ := rfl
  rw [norm] at p
  have p5 := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 496000000000 up)
  have ranks5 := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 600000000000 up)
  simp only [Nat.add_mul,Nat.mul_assoc] at p p5 ranks5 base packBound ⊢
  omega

theorem execute_bounds (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let out := execute I b fit c pad neg
    let r := ProvenancePass.complete I b fit c pad neg
    Extension r.state.heap out.heap ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤313000*(N I+1)^5 ∧ out.heap.allocatedWords<2^(globalWidth I b) ∧
    out.bitOperations≤52000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let r := ProvenancePass.complete I b fit c pad neg
  let q := globalWidth I b
  let out := fromResult I b fit c pad neg r (boundary_room I b fit c pad neg)
  let A := N I+1
  let L := combinedWidth I b
  obtain ⟨ext,next,words,cost⟩ := actual_frame I b fit c pad neg r (boundary_room I b fit c pad neg)
  have a : 0<A := by dsimp [A]; omega
  have s := result_size I b c r
  have poly := size_poly r.size A a s
  have prev : r.state.heap.allocatedWords≤310000*A^5 :=
    (ProvenancePass.full_provenance_root I b fit c pad neg).2.2.2.2.2.2.2.2.1
  have up : A^4≤A^5 := Nat.pow_le_pow_right a (by decide)
  have totalWords : out.heap.allocatedWords≤313000*A^5 := by
    change out.heap.allocatedWords=_ at words
    rw [words]
    omega
  have cap := ProvenancePass.accounting_fits I b
  have pos : 1≤L^2 := by
    have h := count_log_positive I
    apply Nat.one_le_pow
    dsimp [L,combinedWidth]
    omega
  have compare := Nat.mul_le_mul
    (Nat.mul_le_mul_right (A^5) (show 313000≤51000000000000000 by decide)) pos
  simp only [Nat.mul_one] at compare
  have budget := ProvenancePass.complete_cost I b fit c pad neg
  change r.bitOperations+2*r.size*r.size*(48*fee q)≤51000000000000000*A^5*L^2 at budget
  have base : r.bitOperations≤51000000000000000*A^5*L^2 :=
    Nat.le_trans (Nat.le_add_right _ _) budget
  have room := boundary_room I b fit c pad neg
  change r.state.heap.next+2*r.size+4<2^q at room
  have nextSmall : out.heap.next<2^q := by
    change out.heap.next=r.state.heap.next+2*r.size+4 at next
    rw [next]
    exact room
  dsimp only [execute]
  exact ⟨ext,nextSmall,totalWords,Nat.lt_of_le_of_lt (Nat.le_trans totalWords compare) cap,
    prefix_cost_algebra A L r.size (fee q) r.bitOperations out.bitOperations a poly.1
      (global_fee_linear I b) base cost⟩

end Ohlc.WitnessConstruction

