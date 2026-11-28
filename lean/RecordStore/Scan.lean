import RecordStore.SlotChecks
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def slotAt {w : Nat} (x : Array (Word w)) (cap n d base : Nat) (h : base+22≤x.size) : BitWork Bool :=
  let q := parserWidth w
  let block := bankOf x 22 base h (by decide)
  let checked := slotChecks q cap n d (field block.value)
  ⟨checked.value,block.bitOperations+checked.bitOperations+32*fee q⟩

theorem slot_at_exact {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (ce : cap=2^w) (n d base : Nat) (h : base+22≤x.size) :
    (slotAt x cap n d base h).value=
      ((slotOfFields (readBlock x 22 base h).value).bind
        (decodeBound large cap ce n d)).isSome := by
  unfold slotAt
  dsimp only
  rw [source_field_list,slot_packet_exact]
  exact slot_checks_exact large cap ce _ n d _ _ (fun i=>bank_word x 22 base h (by decide) i)

theorem slot_at_cost {w : Nat} (x : Array (Word w)) (cap n d base : Nat) (h : base+22≤x.size) :
    (slotAt x cap n d base h).bitOperations≤2133*fee (parserWidth w) := by
  have a := bank_cost x 22 base h (by decide)
  have b := slot_checks_cost (bankOf x 22 base h (by decide)).value cap n d id
  change _≤101*fee (parserWidth w) at a
  change (slotChecks _ cap n d (field (bankOf x 22 base h (by decide)).value)).bitOperations≤_ at b
  dsimp only [slotAt]
  omega

structure ScanResult where
  accepted : Bool
  visited : Nat
  bitOperations : Nat

/-- Same cursor and early rejection as scanSyntax. Only the per-slot
    decoder is replaced. The result retains no scratch pointer. -/
def scanRecords {w : Nat} (x : Array (Word w)) (cap n d : Nat) :
    (k base : Nat) → base+22*k≤x.size → ScanResult
  | 0,_,_ => ⟨true,0,16*fee (parserWidth w)⟩
  | k+1,base,h =>
    let test := slotAt x cap n d base (by omega)
    let fixed := test.bitOperations+32*fee (parserWidth w)
    if test.value then
      let tail := scanRecords x cap n d k (base+22) (by omega)
      ⟨tail.accepted,tail.visited+1,fixed+tail.bitOperations⟩
    else ⟨false,1,fixed⟩

theorem scan_records_exact {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (ce : cap=2^w) (n d k base : Nat) (h : base+22*k≤x.size) (start : Nat) :
    (scanRecords x cap n d k base h).accepted=(scanSyntax x large cap ce n d k base h start).value := by
  induction k generalizing base start with
  | zero => rfl
  | succ k ih =>
    rw [scanRecords,scanSyntax]
    dsimp only
    rw [slot_at_exact x large cap ce]
    cases e : slotOfFields (readBlock x 22 base (by omega)).value with
    | none => rfl
    | some p =>
      simp only [Option.bind_some]
      by_cases yes : (decodeBound large cap ce n d p).isSome=true
      · simp only [if_pos yes]
        exact ih _ _ _
      · simp only [if_neg yes]

theorem scan_records_bounds {w : Nat} (x : Array (Word w)) (cap n d k base : Nat) (h : base+22*k≤x.size) :
    let r := scanRecords x cap n d k base h
    r.visited≤k ∧ 24*r.visited≤22*k+2*k ∧
      r.bitOperations≤(2165*k+16)*fee (parserWidth w) ∧
      (r.accepted=true → r.visited=k) := by
  induction k generalizing base with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _=>rfl⟩
  | succ k ih =>
    dsimp only
    rw [scanRecords]
    dsimp only
    have hd := slot_at_cost x cap n d base (by omega)
    split
    · have ⟨v,words,c,all⟩ := ih (base+22) (by omega)
      dsimp only at v words c all ⊢
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul] at c ⊢
      exact ⟨by omega,by omega,by omega,fun pass=>by rw [all pass]⟩
    · dsimp only
      simp only [Nat.mul_add,Nat.mul_one,Nat.add_mul]
      exact ⟨by omega,by omega,by omega,by intro e; cases e⟩

end Ohlc.RecordStore


