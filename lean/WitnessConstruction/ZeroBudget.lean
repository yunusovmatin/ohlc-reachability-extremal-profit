import WitnessConstruction.ZeroActual
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
namespace Ohlc.WitnessConstruction
open Weighted Storage Bit RankedStore
attribute [local irreducible] ProvenancePass.complete execute executeRanked executeZero

theorem prefix_polynomials (n A : Nat) (pos : 0<A) (dim : n≤32*A^2) :
    1024*(n+1)^3+72+(60*n*n*n+60*n*n+46*n+78)≤50000000*A^6 ∧
    313000*A^5+closureFootprint n+n*(2*n+6)+n+2≤500000*A^6 := by
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ pos
  have one6 : 1≤A^6 := Nat.one_le_pow _ _ pos
  have plus : n+1≤33*A^2 := by omega
  have pow := Nat.pow_le_pow_left plus 3
  rw [Nat.mul_pow,←Nat.pow_mul] at pow
  have m1 : n≤n+1 := Nat.le_succ _
  have m2 : n*n≤(n+1)*(n+1) := Nat.mul_le_mul m1 m1
  have m3 : n*n*n≤(n+1)^3 := by
    have t := Nat.mul_le_mul m2 m1
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using t
  have square : n*n≤(n+1)^3 := by
    have h := Nat.mul_le_mul m2 (show 1≤n+1 by omega)
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using h
  have up1 : n≤(n+1)^3 := by
    have h := Nat.mul_le_mul m1 (show 1≤(n+1)^2 from Nat.one_le_pow _ _ (by omega))
    simp only [Nat.mul_one] at h
    rw [Nat.mul_comm] at h
    exact h
  have op : 1≤(n+1)^3 := Nat.one_le_pow _ _ (by omega)
  have eqN : 33^3=35937 := by decide
  rw [eqN] at pow
  change (n+1)^3≤35937*A^6 at pow
  have e3 : 60*n*n*n=60*(n*n*n) := by ac_rfl
  have e2 : 60*n*n=60*(n*n) := by ac_rfl
  constructor
  · rw [e3,e2]
    omega
  · have a2 := Nat.pow_le_pow_right pos (show 2≤6 by decide)
    have a4 := Nat.pow_le_pow_right pos (show 4≤6 by decide)
    have a5 := Nat.pow_le_pow_right pos (show 5≤6 by decide)
    have sq := Nat.pow_le_pow_left dim 2
    have cu := Nat.pow_le_pow_left dim 3
    rw [Nat.mul_pow,←Nat.pow_mul] at sq cu
    change n^2≤1024*A^4 at sq
    change n^3≤32768*A^6 at cu
    have sq' : n*n≤1024*A^4 := by simpa only [Nat.pow_two] using sq
    have eq3 : n^3=n*n*n := by simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    have eq2 : n^2=n*n := Nat.pow_two _
    rw [eq3] at cu
    have words : n*(2*n+6)=2*(n*n)+6*n := by rw [Nat.mul_add]; ac_rfl
    rw [closure_footprint_polynomial,eq3,eq2,words]
    omega

theorem zero_charge_compose (A L F P Z X : Nat) (pos : 0<A)
    (feeBound : F≤16000000*L^2)
    (prep : P≤52000000000000000*A^5*L^2) (z x : Nat)
    (closure : Z≤P+z*F) (paths : X≤Z+x*F) (factors : z+x≤50000000*A^6) :
    X≤53000000000000000*A^6*L^2 := by
  have step : X≤P+(z+x)*F := by rw [Nat.add_mul]; omega
  have f := Nat.mul_le_mul factors feeBound
  have eq : (50000000*A^6)*(16000000*L^2)=800000000000000*A^6*L^2 := by
    calc
      _=(50000000*16000000)*A^6*L^2 := by ac_rfl
      _=_ := rfl
  rw [eq] at f
  have up := Nat.mul_le_mul_right (L^2)
    (Nat.mul_le_mul_left 52000000000000000 (Nat.pow_le_pow_right pos (show 5≤6 by decide)))
  simp only [Nat.mul_assoc] at f up prep ⊢
  omega

theorem zero_prefix_budget (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let out := executeZero I b fit c pad neg
    out.heap.allocatedWords≤500000*(N I+1)^6 ∧
    out.bitOperations≤53000000000000000*(N I+1)^6*(combinedWidth I b)^2 := by
  let p := execute I b fit c pad neg
  let z := executeRanked I b fit c pad neg
  let out := executeZero I b fit c pad neg
  let r := ProvenancePass.complete I b fit c pad neg
  let A := N I+1
  let L := combinedWidth I b
  have pos : 0<A := by dsimp [A]; omega
  have prep := execute_bounds I b fit c pad neg
  have zr := ranked_boundary_root I b fit c pad neg
  have root := zero_boundary_root I b fit c pad neg
  have poly := prefix_polynomials r.size A pos (result_size I b c r)
  have pwords : p.heap.allocatedWords≤313000*A^5 := prep.2.2.1
  have words : out.heap.allocatedWords≤p.heap.allocatedWords+closureFootprint r.size+r.size*(2*r.size+6)+r.size+2 :=
    root.2.2.2.2.2.2.2.1
  have zc : z.bitOperations≤p.bitOperations+(1024*(r.size+1)^3+72)*fee (globalWidth I b) :=
    zr.2.2.2.2.2.2.2
  have xc : out.bitOperations≤z.bitOperations+(60*r.size*r.size*r.size+60*r.size*r.size+46*r.size+78)*fee (globalWidth I b) :=
    root.2.2.2.2.2.2.2.2
  have pc : p.bitOperations≤52000000000000000*A^5*L^2 := prep.2.2.2.2
  have total : out.heap.allocatedWords≤500000*A^6 := by omega
  exact ⟨total,zero_charge_compose A L (fee (globalWidth I b)) p.bitOperations z.bitOperations out.bitOperations
    pos (global_fee_linear I b) pc _ _ zc xc poly.1⟩

end Ohlc.WitnessConstruction

