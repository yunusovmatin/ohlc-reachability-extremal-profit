import WitnessIntegration.Core
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessIntegration
open Tropical Efficient Witness Weighted

/-- Exactly the score scans performed for all cells of one selected table. -/
def scanTable {n : Nat} {α : Type} (score : Fin n → Fin n → α → Weight) (labels : List α) :
    Vector (Vector (ScanResult α) n) n :=
  Vector.ofFn fun i => Vector.ofFn fun j => measuredSelect (score i j) labels

theorem scan_table_cell {n : Nat} {α : Type} (score : Fin n → Fin n → α → Weight)
    (labels : List α) (i j : Fin n) :
    (scanTable score labels)[i][j].value=select (score i j) labels ∧
      (scanTable score labels)[i][j].evaluations=labels.length := by
  simp [scanTable,measured_select_value,measured_select_evaluations]

def scanCalls {n : Nat} {α : Type} (scores : Vector (Vector (ScanResult α) n) n) : Nat :=
  ((List.finRange n).map fun i => ((List.finRange n).map fun j => scores[i][j].evaluations).sum).sum

theorem scan_calls {n : Nat} {α : Type} (score : Fin n → Fin n → α → Weight) (labels : List α) :
    scanCalls (scanTable score labels)=n*n*labels.length := by
  unfold scanCalls
  have row : ∀i : Fin n,((List.finRange n).map fun j => (scanTable score labels)[i][j].evaluations).sum=
      n*labels.length := by
    intro i
    rw [sum_constant _ _ labels.length (fun j _ => (scan_table_cell score labels i j).2),List.length_finRange]
  rw [sum_constant _ _ (n*labels.length) (fun i _ => row i),List.length_finRange,Nat.mul_assoc]

theorem zero_choice_scans {n : Nat} (A Z : Dense n) :
    let table := scanTable (zeroTerm A Z) (zeroLabels n)
    (∀i j : Fin n,table[i][j].value=zeroChoice A Z i j) ∧ scanCalls table=n*n*(n+1) := by
  refine ⟨fun i j => (scan_table_cell _ _ i j).1,?_⟩
  rw [scan_calls]
  simp [zeroLabels]

theorem product_choice_scans {n : Nat} (a b : Roots n) :
    let table := scanTable (productTerm a b) (List.finRange n)
    (∀i j : Fin n,table[i][j].value=productChoice a b i j) ∧ scanCalls table=n*n*n := by
  refine ⟨fun i j => (scan_table_cell _ _ i j).1,?_⟩
  rw [scan_calls,List.length_finRange]

/-- Count product invocations alongside the identical one-half-recursion schedule. -/
def countedPower {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) : Witness.State n × Nat :=
  if h : t=0 then (installIdentity pool,0) else
    let half := countedPower pool base (t/2)
    let square := multiply half.1.pool half.1.roots half.1.roots
    if t%2=0 then (square,half.2+1) else (multiply square.pool square.roots base,half.2+2)
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem counted_power {n : Nat} (pool : Pool n) (base : Roots n) (t : Nat) :
    (countedPower pool base t).1=Witness.power pool base t ∧
      (countedPower pool base t).2≤2*binaryDepth t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [countedPower,Witness.power,dif_pos rfl,dif_pos rfl]
      exact ⟨rfl,Nat.zero_le _⟩
    · obtain ⟨value,bound⟩ := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      rw [countedPower,Witness.power,dif_neg zero,dif_neg zero,binary_depth_step t zero]
      dsimp only
      rw [value]
      split <;> constructor <;> first | rfl | omega
/-- The two block products occur only on the positive-budget branch. -/
def countedCore {n : Nat} (d : Source n) (t : Nat) : Witness.State n × Nat :=
  let pool := initial d
  let zero := zeroRoots pool.zero
  if t=0 then (⟨pool,zero⟩,0) else
    let u := install pool (unit d) 1
    let left := multiply u.pool zero u.roots
    let block := multiply left.pool left.roots zero
    let p := countedPower block.pool block.roots t
    (p.1,p.2+2)

theorem counted_core {n : Nat} (d : Source n) (t : Nat) :
    (countedCore d t).1=core d t ∧ (countedCore d t).2≤2*binaryDepth t+2 := by
  by_cases empty : t=0
  · rw [countedCore,core,if_pos empty,if_pos empty]
    exact ⟨rfl,Nat.zero_le _⟩
  · let pool := initial d
    let zero := zeroRoots pool.zero
    let u := install pool (unit d) 1
    let left := multiply u.pool zero u.roots
    let block := multiply left.pool left.roots zero
    have h := counted_power block.pool block.roots t
    rw [countedCore,core,if_neg empty,if_neg empty]
    exact ⟨h.1,Nat.add_le_add_right h.2 2⟩

/-- These counts cover score evaluations in witness choices only.
    They exclude numeric zero closure and the cost of carrying out a score evaluation. -/
def witnessProbes {n : Nat} (d : Source n) (t : Nat) : Nat :=
  n*n*(n+1)+(countedCore d t).2*(n*n*n)

theorem witness_probes_bound (I : Instance) {n : Nat} (d : Source n)
    (t : Nat) (small : t≤I.params.K) (size : n≤32*(N I+1)^2) :
    witnessProbes d t≤180000*(N I+1)^6*(Total.ceilLog2 (I.params.K+1)+1) := by
  let A := N I+1
  let κ := Total.ceilLog2 (I.params.K+1)
  have depth := binary_depth_mono small
  rw [←Total.ceil_log2_quota I.params] at depth
  have c := (counted_core d t).2
  have c' : (countedCore d t).2+1≤5*(κ+1) := by dsimp only [κ]; omega
  have pos : 1≤A^2 := Nat.one_le_pow _ _ (by dsimp [A]; omega)
  have big : n+1≤33*A^2 := by change n≤32*A^2 at size; omega
  have f : n≤n+1 := Nat.le_succ n
  have cube := Nat.mul_le_mul (Nat.mul_le_mul f f) (Nat.le_refl (n+1))
  have term := Nat.mul_le_mul (Nat.le_refl (countedCore d t).2)
    (Nat.mul_le_mul (Nat.mul_le_mul f f) f)
  have add := Nat.add_le_add cube term
  have caps := Nat.mul_le_mul c' (Nat.pow_le_pow_left big 3)
  have expanded : (33*A^2)^3=35937*A^6 := by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [expanded] at caps
  have form : 5*(κ+1)*(35937*A^6)=179685*A^6*(κ+1) := by
    calc
      _=(5*35937)*A^6*(κ+1) := by ac_rfl
      _=_ := rfl
  rw [form] at caps
  have gap := Nat.mul_le_mul_right (κ+1) (Nat.mul_le_mul_right (A^6) (show 179685≤180000 by decide))
  have group : ((countedCore d t).2+1)*(n+1)^3=
      (n+1)*(n+1)*(n+1)+(countedCore d t).2*((n+1)*(n+1)*(n+1)) := by
    simp only [Nat.add_mul,Nat.one_mul,Nat.pow_succ,Nat.pow_zero,Nat.one_mul]
    exact Nat.add_comm _ _
  rw [group] at caps
  exact Nat.le_trans add (Nat.le_trans caps gap)

end Ohlc.WitnessIntegration

