import WitnessSchedule.Query
import WitnessSchedule.LayoutCost
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 750000
set_option cleanup.letToHave false
namespace Ohlc.WitnessSchedule
open Weighted Tropical Total Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction
attribute [local irreducible] ProvenancePass.complete executeZero executeAt WitnessIntegration.sourceOf

def addBudgetCharge {q : Nat} (a : Action q (QueryHandles q)) (layout : BitWork Nat) : Action q (QueryHandles q) :=
  ⟨a.value,a.heap,a.bitOperations+4*layout.bitOperations+8*fee layout.value⟩

/-- Choose the manuscript's exact budget, then run one stored query. -/
def runBudget (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (QueryHandles (globalWidth I b)) :=
  let t := budget I.params c
  let a := (executeAt I b fit c pad neg t (budget_le_quota I.params c)).out
  addBudgetCharge a (layoutWork I b)

theorem budget_total_charge (I : Instance) (b work : Nat)
    (bound : work≤100000000000000000*(N I+1)^6*(ceilLog2 (I.params.K+1)+1)*(combinedWidth I b)^2) :
    work+4*(layoutWork I b).bitOperations+8*fee (layoutWork I b).value≤202000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
  let A := N I+1
  let k := ceilLog2 (I.params.K+1)
  let L := combinedWidth I b
  have pos : 1≤k := PowerStore.quota_depth_positive I
  have a : 1≤A^6 := Nat.one_le_pow 6 A (by dsimp only [A]; omega)
  have up : k+1≤2*k := by omega
  have m := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left (A^6) up)
  have f : fee (globalWidth I b)≤16000000*L^2 := global_fee_linear I b
  have rise : A≤A^6 := by
    have h := Nat.pow_le_pow_right (show 0<A by dsimp only [A]; omega) (show 1≤6 by decide)
    simpa only [Nat.pow_one] using h
  have r : A*L^2≤A^6*k*L^2 := by
    have both := Nat.mul_le_mul rise pos
    simpa only [Nat.mul_one] using Nat.mul_le_mul_right (L^2) both
  have layout : (layoutWork I b).bitOperations≤21*A*fee (globalWidth I b) := layout_work_charge I b
  have init : 4*(layoutWork I b).bitOperations+8*fee (layoutWork I b).value≤1472000000*(A^6*k*L^2) := by
    rw [layout_work_value]
    have pad : 4*(21*A*fee (globalWidth I b))+8*fee (globalWidth I b)≤92*A*fee (globalWidth I b) := by
      have m := Nat.mul_le_mul_right (fee (globalWidth I b)) (show 1≤A by dsimp only [A]; omega)
      simp only [Nat.mul_one,Nat.mul_assoc] at m ⊢
      omega
    calc
      _≤92*A*fee (globalWidth I b) := Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 layout) _) pad
      _≤92*A*(16000000*L^2) := Nat.mul_le_mul_left _ f
      _=1472000000*(A*L^2) := by
        rw [←show (92*16000000:Nat)=1472000000 by decide]
        ac_rfl
      _≤_ := Nat.mul_le_mul_left 1472000000 r
  have charge : work≤200000000000000000*(A^6*k*L^2) := by
    calc
      _≤100000000000000000*A^6*(k+1)*L^2 := bound
      _=100000000000000000*(A^6*(k+1)*L^2) := by ac_rfl
      _≤100000000000000000*(A^6*(2*k)*L^2) := Nat.mul_le_mul_left _ m
      _=200000000000000000*(A^6*k*L^2) := by
        rw [←show (100000000000000000*2:Nat)=200000000000000000 by decide]
        ac_rfl
  have rhs : 202000000000000000*A^6*k*L^2=202000000000000000*(A^6*k*L^2) := by ac_rfl
  change work+4*(layoutWork I b).bitOperations+8*fee (layoutWork I b).value≤202000000000000000*A^6*k*L^2
  rw [rhs]
  omega

theorem budget_charge_preserves {q n : Nat} (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (state : Witness.State n) (z : Action q (ZeroHandles q)) (t A k L cap : Nat)
    (a : QueryResult large space dim state z t A k L) (layout : BitWork Nat)
    (bound : a.out.bitOperations+4*layout.bitOperations+8*fee layout.value≤cap) :
    let x := addBudgetCharge a.out layout
    x.value.zero=z.value ∧ Extension z.heap x.heap ∧
    RootRep x.heap dim x.value.current.root state.roots ∧
    DirRep x.heap large space dim x.value.current.dir state.pool ∧
    x.value.current.root.count.val=t ∧ x.heap.next<2^q ∧
    x.heap.allocatedWords≤500000*A^6+14+(slots t+2)*stepWords n ∧ x.bitOperations≤cap :=
  ⟨a.ok.zero,a.ok.frame,a.ok.root,a.ok.directory,a.ok.count,a.ok.address,a.ok.words,bound⟩

/-- The original-input root. Its value is a finite set of live handles
    and a bounded-width, store-backed chronology, with one charged query. -/
theorem original_query_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let t := budget I.params c
    let z := executeZero I b fit c pad neg
    let x := runBudget I b fit c pad neg
    x.value.zero=z.value ∧ Extension z.heap x.heap ∧
    RootRep x.heap r.dimension x.value.current.root (core d t).roots ∧
    DirRep x.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension
      x.value.current.dir (core d t).pool ∧
    x.value.current.root.count.val=t ∧ x.heap.next<2^(globalWidth I b) ∧
    x.heap.allocatedWords≤500000*(N I+1)^6+14+(slots t+2)*stepWords r.size ∧
    x.bitOperations≤202000000000000000*(N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2 := by
  let t := budget I.params c
  let a := executeAt I b fit c pad neg t (budget_le_quota I.params c)
  exact budget_charge_preserves _ _ _ _ _ _ _ _ _ _ a (layoutWork I b) (budget_total_charge I b _ a.ok.cost)

end Ohlc.WitnessSchedule
