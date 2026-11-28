import RecordStore.Scan
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

/-- Accumulator form of the checked cursor loop. Scratch references cannot
    enter the recursive state or the returned result. -/
def scanTail {w : Nat} (x : Array (Word w)) (cap n d : Nat) :
    (k base : Nat) → base+22*k≤x.size → Nat → Nat → ScanResult
  | 0,_,_,count,cost => ⟨true,count,cost+16*fee (parserWidth w)⟩
  | k+1,base,h,count,cost =>
    let test := slotAt x cap n d base (by omega)
    let next := cost+test.bitOperations+32*fee (parserWidth w)
    if test.value then scanTail x cap n d k (base+22) (by omega) (count+1) next
    else ⟨false,count+1,next⟩

theorem scan_tail_exact {w : Nat} (x : Array (Word w)) (cap n d k base : Nat)
    (h : base+22*k≤x.size) (count cost : Nat) :
    let s := scanRecords x cap n d k base h
    scanTail x cap n d k base h count cost=
      ⟨s.accepted,count+s.visited,cost+s.bitOperations⟩ := by
  induction k generalizing base count cost with
  | zero => simp [scanTail,scanRecords]
  | succ k ih =>
    simp only [scanTail,scanRecords]
    by_cases ok : (slotAt x cap n d base (by omega)).value=true
    · simp only [if_pos ok,ih,ScanResult.mk.injEq,true_and]
      omega
    · simp only [if_neg ok,ScanResult.mk.injEq,true_and]
      omega

theorem scan_tail_zero {w : Nat} (x : Array (Word w)) (cap n d k base : Nat)
    (h : base+22*k≤x.size) :
    scanTail x cap n d k base h 0 0=scanRecords x cap n d k base h := by
  rw [scan_tail_exact]
  cases scanRecords x cap n d k base h <;> simp only [Nat.zero_add]

end Ohlc.RecordStore



