import WitnessFinish.One
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Total Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration Arena
attribute [local irreducible] ProvenancePass.complete executeZero WitnessIntegration.sourceOf runBudget

structure QueryPacket (q : Nat) where
  handles : QueryHandles q
  terminal : Option (Hit q)

def runOne (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    Action (globalWidth I b) (QueryPacket (globalWidth I b)) :=
  let x := runBudget I b fit c pad neg
  let ready := actual_ready I b fit c pad neg
  let term := liftSelect x.heap (StoredPreparation.record_space I b) (ProvenancePass.complete I b fit c pad neg).dimension x.value ready.count
  let layout := layoutWork I b
  ⟨⟨x.value,term.value⟩,x.heap,x.bitOperations+term.bitOperations+12*fee layout.value+3*layout.bitOperations⟩

def budgetFactor (I : Instance) (b : Nat) : Nat :=
  (N I+1)^6*ceilLog2 (I.params.K+1)*(combinedWidth I b)^2

theorem one_extra_bound (I : Instance) (b t d work : Nat) (small : t≤I.params.K)
    (len : d≤2*binaryDepth t+4)
    (ops : work≤(56*d+150)*fee (globalWidth I b)) :
    work+12*fee (globalWidth I b)≤8000000000*budgetFactor I b := by
  let k := ceilLog2 (I.params.K+1)
  let L := combinedWidth I b
  let A := N I+1
  have kp : 1≤k := PowerStore.quota_depth_positive I
  have depth : binaryDepth t≤k := PowerStore.depth_budget I t small
  have cf : 56*d+150+12≤498*k := by omega
  have h := Nat.mul_le_mul_right (fee (globalWidth I b)) cf
  rw [Nat.add_mul] at h
  have h' : work+12*fee (globalWidth I b)≤498*k*fee (globalWidth I b) := by omega
  have f : fee (globalWidth I b)≤16000000*L^2 := global_fee_linear I b
  have apos : 1≤A^6 := Nat.one_le_pow 6 A (by dsimp only [A]; omega)
  have rise : k*L^2≤A^6*k*L^2 := by
    have m := Nat.mul_le_mul_right (k*L^2) apos
    simpa only [Nat.one_mul,Nat.mul_assoc] using m
  calc
    _≤498*k*fee (globalWidth I b) := h'
    _≤498*k*(16000000*L^2) := Nat.mul_le_mul_left _ f
    _=7968000000*(k*L^2) := by rw [←show (498*16000000:Nat)=7968000000 by decide]; ac_rfl
    _≤8000000000*budgetFactor I b := Nat.mul_le_mul (by decide) rise

structure OneOK (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (a : Action (globalWidth I b) (QueryPacket (globalWidth I b))) : Prop where
  heap : a.heap=(runBudget I b fit c pad neg).heap
  handles : a.value.handles=(runBudget I b fit c pad neg).value
  selected : let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    Selected a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension
      a.value.handles d (budget I.params c) a.value.terminal
  capacity : a.heap.next<2^(globalWidth I b)
  words : a.heap.allocatedWords≤500000*(N I+1)^6+14+
    (slots (budget I.params c)+2)*stepWords (Bridge.vertices I).length
  cost : a.bitOperations≤203000000000000000*budgetFactor I b

theorem one_cost_sum (start endWork layout F base : Nat)
    (a : start≤202000000000000000*base)
    (b : endWork+12*F≤8000000000*base)
    (c : layout≤336000000*base) :
    start+endWork+12*F+3*layout≤203000000000000000*base := by omega

theorem layout_factor_bound (I : Instance) (b : Nat) :
    (layoutWork I b).bitOperations≤336000000*budgetFactor I b := by
  have layout := layout_work_charge I b
  have af : (N I+1)≤(N I+1)^6*ceilLog2 (I.params.K+1) := by
    have rise := Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤6 by decide)
    have k := PowerStore.quota_depth_positive I
    simpa only [Nat.pow_one,Nat.mul_one] using Nat.mul_le_mul rise k
  have scale := Nat.mul_le_mul (Nat.mul_le_mul_left 21 af) (global_fee_linear I b)
  have rearrange : (21*((N I+1)^6*ceilLog2 (I.params.K+1)))*(16000000*(combinedWidth I b)^2)=336000000*budgetFactor I b := by
    unfold budgetFactor
    rw [←show (21*16000000:Nat)=336000000 by decide]
    ac_rfl
  rw [rearrange] at scale
  exact Nat.le_trans layout scale

theorem actual_one_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    OneOK I b fit c pad neg (runOne I b fit c pad neg) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let x := runBudget I b fit c pad neg
  let t := budget I.params c
  let sp := StoredPreparation.record_space I b
  let ready := actual_ready I b fit c pad neg
  let term := liftSelect x.heap sp r.dimension x.value ready.count
  have root := original_query_root I b fit c pad neg
  have sel := lift_select_exact x.heap (global_large I b) sp r.dimension x.value d t ready
    root.2.2.1 root.2.2.2.1 (actual_cells_valid I b fit c pad neg t)
  have len : x.value.current.dir.length.val≤2*binaryDepth t+4 := by
    rw [root.2.2.2.1.length]
    exact core_layers d t
  have e := one_extra_bound I b t _ _ (budget_le_quota I.params c) len
    (lift_select_cost x.heap sp r.dimension x.value ready.count)
  have start : x.bitOperations≤202000000000000000*budgetFactor I b := by
    have h := root.2.2.2.2.2.2.2
    simpa only [budgetFactor,Nat.mul_assoc] using h
  have hist : x.heap.allocatedWords≤500000*(N I+1)^6+14+
      (slots t+2)*stepWords (Bridge.vertices I).length := by
    rw [←congrArg stepWords r.canonical]
    exact root.2.2.2.2.2.2.1
  refine ⟨rfl,rfl,sel,root.2.2.2.2.2.1,hist,?_⟩
  change x.bitOperations+term.bitOperations+12*fee (layoutWork I b).value+3*(layoutWork I b).bitOperations≤_
  rw [layout_work_value]
  exact one_cost_sum _ _ _ _ _ start e (layout_factor_bound I b)

end Ohlc.WitnessFinish
