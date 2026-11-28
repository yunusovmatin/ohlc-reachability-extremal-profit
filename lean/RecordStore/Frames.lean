import RecordStore.Accounting
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

/-- Uncommitted slots are untouched even when a later header, slot, or
    trailing-data check rejects the certificate. -/
theorem walk_uncommitted {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (ce : cap=2^w)
    (ids : List (Fin 10)) (start base : Nat) (bound : start+ids.length≤10)
    (dst : Bank (parserWidth w) 166) (i : Fin 166) :
    let r := walk x large cap ce ids start base bound dst
    16+15*r.used≤i.val → (raw r.bank i).value=(raw dst i).value := by
  induction ids generalizing start base dst with
  | nil => dsimp only [walk]; intro _; rfl
  | cons id ids ih =>
    simp only [List.length_cons] at bound
    dsimp only
    rw [walk]
    dsimp only
    split
    · intro _; rfl
    · rename_i ready _
      let put := copyInto ready.bank dst (16+15*start) (by omega) 15 (by decide)
      let tail := walk x large cap ce ids (start+1) ready.next (by omega) put.value
      change 16+15*tail.used≤i.val → (raw tail.bank i).value=(raw dst i).value
      intro unused
      have later : (raw tail.bank i).value=(raw put.value i).value :=
        ih (start+1) ready.next (by omega) put.value unused
      have lower : start+1≤tail.used := (walk_counters x large cap ce ids (start+1)
        ready.next (by omega) put.value).1
      rw [later]
      unfold put
      rw [copy_into_values,dif_neg (by omega)]

def handoffWithCap {w : Nat} (d : Bank (parserWidth w) 166) : BitWork (Option (View w)) :=
  let c := doubleWork (parserWidth w) w 1 0
  let out := handoff d c.value (by rw [double_value,Nat.one_mul])
  ⟨out.value,c.bitOperations+out.bitOperations+16*fee (parserWidth w)⟩

theorem handoff_with_cap_exact {w : Nat} (d : Bank (parserWidth w) 166) (v : View w)
    (rep : DirectoryRep d v) (ten : v.headers.length=10) : (handoffWithCap d).value=some v :=
  handoff_exact d _ _ v rep ten

theorem handoff_with_cap_cost {w : Nat} (d : Bank (parserWidth w) 166) :
    (handoffWithCap (w:=w) d).bitOperations≤(8*w+3686)*fee (parserWidth w) := by
  have h := handoff_cost (w:=w) d (doubleWork (parserWidth w) w 1 0).value (by rw [double_value,Nat.one_mul])
  dsimp only [handoffWithCap]
  rw [double_cost,Nat.zero_add]
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end Ohlc.RecordStore


