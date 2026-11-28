import WitnessCertificate.BufferRead
import WitnessDag.Corruption
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Witness

/-- Recheck a finite cached terminal annotation against the referenced node
    and the independently supplied terminal endpoints and resource budget. -/
def checkFiniteRoot {n : Nat} (lookup : Ref n → Cell n) (i j : Fin n)
    (budget : Nat) (r : RootClaim n) : Bool :=
  match lookup r.root.reference with
  | none => false
  | some a => decide (a.start=i ∧ a.finish=j ∧ a.count=budget ∧ a.count=r.count ∧
      a.gain=r.root.gain)

theorem check_finite_root_iff {n : Nat} (lookup : Ref n → Cell n) (i j : Fin n)
    (budget : Nat) (r : RootClaim n) :
    checkFiniteRoot lookup i j budget r=true ↔
      ∃ a, lookup r.root.reference=some a ∧ a.start=i ∧ a.finish=j ∧
        a.count=budget ∧ a.count=r.count ∧ a.gain=r.root.gain := by
  cases h : lookup r.root.reference <;> simp [checkFiniteRoot,h]

theorem check_forged_finite_root {n : Nat} (lookup : Ref n → Cell n) (i j : Fin n)
    (budget : Nat) (r : RootClaim n) (ok : checkFiniteRoot lookup i j budget r=true) :
    checkFiniteRoot lookup i j budget {r with root:={r.root with gain:=r.root.gain+1}}=false := by
  obtain ⟨a,atKey,_,_,_,_,gain⟩ := (check_finite_root_iff _ _ _ _ _).mp ok
  simp only [checkFiniteRoot,atKey,decide_eq_false_iff_not]
  intro bad
  have g := bad.2.2.2.2
  change a.gain=r.root.gain+1 at g
  omega

end Ohlc.WitnessCertificate

