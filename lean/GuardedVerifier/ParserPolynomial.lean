import GuardedVerifier.Lookup
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

theorem preflight_width_le {w : Nat} (x : External w) :
    w+natWidth x.words.size+4+3≤8*(w+x.words.size+1) := by
  have small : natWidth x.words.size≤x.words.size+1 :=
    nat_width_of_magnitude _ _ (by omega)
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide) (by omega)))
  omega

theorem parser_cubic_budget (w m : Nat) :
    (6025*m+19024)*fee (parserWidth w)≤
      6584434688*(w+m+1)^3 := by
  let s := w+m+1
  have len : 6025*m+19024≤19024*s := by dsimp only [s]; omega
  have width : parserWidth w+3≤13*s := by unfold parserWidth; dsimp only [s]; omega
  have h := Nat.mul_le_mul len (Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left width 2))
  have eq : (19024*s)*(2048*(13*s)^2)=6584434688*s^3 := by
    calc
      _=(19024*2048*13^2)*(s^2*s) := by rw [Nat.mul_pow]; ac_rfl
      _=_ := by rw [show (19024*2048*13^2:Nat)=6584434688 by decide]; rfl
  rw [eq] at h
  exact h

theorem guarded_parse_polynomial {I : Instance} {b : Nat} (x : External (globalWidth I b+1)) :
    let s := globalWidth I b+1+x.words.size+1
    (guardedParse x).bitOperations≤10000000000*s^3 := by
  let w := globalWidth I b+1
  let m := x.words.size
  let s := w+m+1
  have start := guarded_parse_cost x
  have parser := parser_cubic_budget w m
  have power : s^2≤s^3 := Nat.pow_le_pow_right (by dsimp only [s]; omega) (by decide)
  have front : preflightFee x≤4194304*s^3 := by
    have bound := Nat.mul_le_mul_left (32*2048) (Nat.pow_le_pow_left (preflight_width_le x) 2)
    have e : (32*2048)*(8*s)^2=4194304*s^2 := by
      calc
        _=(32*2048*8^2)*s^2 := by rw [Nat.mul_pow]; ac_rfl
        _=_ := by rw [show (32*2048*8^2:Nat)=4194304 by decide]
    have left : preflightFee x=(32*2048)*(w+natWidth m+4+3)^2 := by
      unfold preflightFee fee
      rw [Nat.mul_assoc]
    rw [left]
    exact Nat.le_trans bound (e ▸ Nat.mul_le_mul_left _ power)
  change (guardedParse x).bitOperations≤10000000000*s^3
  change (guardedParse x).bitOperations≤preflightFee x+(6025*m+19024)*fee (parserWidth w) at start
  change _≤6584434688*s^3 at parser
  omega

end Ohlc.GuardedVerifier

