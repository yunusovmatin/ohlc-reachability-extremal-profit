import RecordStore.Packed
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def parseAt {w : Nat} (x : External w) (large : 12<2^w) : Report (parserWidth w) :=
  let q := parserWidth w
  let cap := doubleWork q w 1 0
  let fixed := preflightFee x+cap.bitOperations+64*fee q
  if boundaryAt x cap.value then
    let r := packedRecords x.words large cap.value (by rw [double_value,Nat.one_mul])
    {r with bitOperations:=fixed+r.bitOperations}
  else ⟨none,0,0,0,fixed⟩

def prefixRecords (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    Report (parserWidth (globalWidth I b+1)) :=
  let cfg := configuration I b
  let w := cfg.value+1
  let same : w=globalWidth I b+1 := congrArg (·+1) (configuration_value I b)
  let out := @parseAt w (cast (congrArg External same.symm) x) (same.symm ▸ widened_large (global_large I b))
  let r := cast (congrArg (fun i=>Report (parserWidth i)) same) out
  {r with bitOperations:=cfg.bitOperations+r.bitOperations+384*fee (parserWidth w)}

theorem prefix_transport (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) (w : Nat)
    (same : w=globalWidth I b+1) :
    (cast (congrArg (fun i=>Report (parserWidth i)) same)
      (@parseAt w (cast (congrArg External same.symm) x) (same.symm ▸ widened_large (global_large I b))),
      fee (parserWidth w)) =
    (parseAt x (widened_large (global_large I b)),fee (parserWidth (globalWidth I b+1))) := by
  subst w
  rfl

theorem prefix_records_eq (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    prefixRecords I b x=
      let r := parseAt x (widened_large (global_large I b))
      {r with bitOperations:=(configuration I b).bitOperations+r.bitOperations+
        384*fee (parserWidth (globalWidth I b+1))} := by
  have h := prefix_transport I b x ((configuration I b).value+1) (congrArg (·+1) (configuration_value I b))
  exact congrArg (fun (r,f) => {r with bitOperations:=(configuration I b).bitOperations+r.bitOperations+384*f}) h

theorem parse_at_exact {w : Nat} (x : External w) (large : 12<2^w) :
    let r := parseAt x large
    r.value.isSome=(viewGuardAt large x).value.isSome ∧
    ∀ v,(viewGuardAt large x).value=some v →
      r.committed=10 ∧ ∃ d,r.value=some d ∧ DirectoryRep d v := by
  dsimp only [parseAt,viewGuardAt]
  let c := doubleWork (parserWidth w) w 1 0
  by_cases h : boundaryAt x c.value
  · simp only [c,if_pos h]
    exact packed_records_exact x.words large c.value (by rw [double_value,Nat.one_mul])
  · simp only [c,if_neg h,Option.isSome_none,true_and]
    intro v e
    cases e

theorem prefix_records_exact (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    r.value.isSome=(checkedView I b x).value.isSome ∧
    ∀ v,(checkedView I b x).value=some v →
      r.committed=10 ∧ ∃ d,r.value=some d ∧ DirectoryRep d v := by
  dsimp only
  rw [prefix_records_eq]
  have same : (checkedView I b x).value=(viewGuardAt (widened_large (global_large I b)) x).value := by
    unfold checkedView
    dsimp only
    rw [view_with_width_exact]
  rw [same]
  exact parse_at_exact x (widened_large (global_large I b))

theorem parse_at_bounds {w : Nat} (x : External w) (large : 12<2^w) :
    let r := parseAt x large
    r.bitOperations≤preflightFee x+(24340*x.words.size+8*w+9172)*fee (parserWidth w) ∧
    r.historyWords≤356+240*x.words.size ∧ r.committed≤10 ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168) := by
  dsimp only [parseAt]
  rw [double_cost,Nat.zero_add]
  split
  · dsimp only
    obtain ⟨cost,words,used,alloc⟩ := packed_records_cost x.words large
      (doubleWork (parserWidth w) w 1 0).value (by rw [double_value,Nat.one_mul])
    refine ⟨?_,words,used,alloc⟩
    simp only [Nat.add_mul,Nat.mul_assoc] at cost ⊢
    omega
  · dsimp only
    refine ⟨?_,by omega,by decide,?_⟩
    · simp only [Nat.add_mul,Nat.mul_assoc]; omega
    · intro d e; cases e

theorem prefix_records_bound (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (prefixRecords I b x).bitOperations≤51000000000*(scale I b x)^3 := by
  let s := scale I b x
  let w := globalWidth I b+1
  have config := configuration_polynomial I b x.words.size
  change _≤30408704*s^3 at config
  have f := scale_fee I b x
  change _≤524288*s^2 at f
  have c := (parse_at_bounds x (widened_large (global_large I b))).1
  change _≤preflightFee x+(24340*x.words.size+8*w+9172)*fee (parserWidth w) at c
  have coef : 24340*x.words.size+8*w+9556≤24340*s := by unfold s scale w; omega
  have f' := Nat.mul_le_mul coef f
  rw [Nat.mul_mul_mul_comm,show s*s^2=s^3 by rw [Nat.pow_succ s 2,Nat.mul_comm]] at f'
  have pre : preflightFee x≤4194304*s^2 := by
    have q := preflight_width_le x
    change w+natWidth x.words.size+4+3≤8*(w+x.words.size+1) at q
    have ws : w+x.words.size+1≤s := by unfold s scale w; omega
    have h := Nat.mul_le_mul_left (32*2048) (Nat.pow_le_pow_left
      (Nat.le_trans q (Nat.mul_le_mul_left 8 ws)) 2)
    simpa only [preflightFee,fee,Nat.mul_pow,←Nat.mul_assoc] using h
  have lift := raise_pow (scale_positive I b x) (show 2≤3 by decide)
  change s^2≤s^3 at lift
  rw [prefix_records_eq]
  change _+_+384*fee (parserWidth w)≤51000000000*s^3
  dsimp only [w] at c f' ⊢
  simp only [Nat.add_mul,Nat.mul_assoc] at c f'
  omega

theorem prefix_history (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    let r := prefixRecords I b x
    r.historyWords≤356+240*x.words.size ∧ r.committed≤10 ∧
    (∀ d,r.value=some d → d.heap.allocatedWords=168) := by
  dsimp only
  rw [prefix_records_eq]
  exact (parse_at_bounds x (widened_large (global_large I b))).2

end Ohlc.RecordStore

