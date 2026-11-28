import Continuation.PrefixEntry
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.Continuation
open Storage Bit Weighted Tropical Witness WitnessCertificate GuardedVerifier StoredNodes ParserRepair CompleteVerifier RecordStore

/-- The length test in the adapter traverses at most ten cells on all
    successful readouts, including arbitrary directory contents. -/
theorem header_read_count {w q : Nat} (d : Bank q 166) (cap : Nat) (ce : cap=2^w)
    (n start : Nat) (bound : start+n≤10) (hs : List (QueryHeader w))
    (e : (readHeaders d cap ce n start bound).value=some hs) : hs.length=n := by
  induction n generalizing start hs with
  | zero =>
    simp only [readHeaders,Option.some.injEq] at e
    subst hs
    rfl
  | succ n ih =>
    unfold readHeaders at e
    dsimp only at e
    split at e
    · cases e
    · rename_i h parsed
      cases t : (readHeaders d cap ce n (start+1) (by omega)).value with
      | none => simp only [t,Option.map_none] at e; cases e
      | some ls =>
        simp only [t,Option.map_some,Option.some.injEq] at e
        subst hs
        simp only [List.length_cons,ih _ _ _ t]

theorem directory_read_count {w : Nat} (d : Bank (parserWidth w) 166) (v : View w)
    (yes : (handoffWithCap (w:=w) d).value=some v) : v.headers.length=10 := by
  unfold handoffWithCap handoff at yes
  dsimp only at yes
  split at yes
  · cases yes
  · rename_i packet found
    cases t : (readHeaders (w:=w) d (doubleWork (parserWidth w) w 1 0).value
      (by rw [double_value,Nat.one_mul]) 10 0 (by decide)).value with
    | none => simp only [t,Option.map_none] at yes; cases yes
    | some hs =>
      simp only [t,Option.map_some,Option.some.injEq] at yes
      subst v
      exact header_read_count d _ _ 10 0 (by decide) hs t

end Ohlc.Continuation

