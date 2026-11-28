import StoredKeys.Cursor
set_option autoImplicit false
namespace Ohlc.StoredKeys
open Storage Bit Arena GuardedVerifier

/-- All cursor arithmetic in the emission branch fits a parser-width register.
    Multiplications used by the cursor guard are bounded by the full extent. -/
theorem cursor_operands {w n : Nat} (d : Word w) (k : Cursor w)
    (pos : 0<n) (space : extent n d.val<2^parserWidth w) :
    n<2^parserWidth w ∧ d.val+2<2^parserWidth w ∧ n*n<2^parserWidth w ∧
    k.val/n<2^parserWidth w ∧ k.val/n/n<2^parserWidth w ∧
    k.val/n%n<2^parserWidth w ∧ k.val%n<2^parserWidth w ∧
    (k.val<extent n d.val → k.val+1<2^parserWidth w) := by
  have a : 1≤n := pos
  have ns : n≤n*n := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left n a
  have sq : 1≤n*n := by omega
  have hp := Nat.mul_le_mul_right (n*n) (show 1≤d.val+2 by omega)
  have dp := Nat.mul_le_mul_left (d.val+2) sq
  simp only [Nat.one_mul,Nat.mul_one] at hp dp
  change n*n≤extent n d.val at hp
  change d.val+2≤extent n d.val at dp
  have q := Nat.lt_of_le_of_lt (Nat.div_le_self k.val n) k.isLt
  exact ⟨by omega,by omega,by omega,q,
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) q,
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) q,
    Nat.lt_of_le_of_lt (Nat.mod_le _ _) k.isLt,
    fun h => Nat.lt_of_le_of_lt (Nat.succ_le_of_lt h) space⟩

theorem fee_bound (w s : Nat) (small : w+1≤s) :
    fee (parserWidth w)≤524288*s^2 := by
  have f : parserWidth w+3≤16*s := by unfold parserWidth; omega
  have h := Nat.mul_le_mul_left 2048 (Nat.pow_le_pow_left f 2)
  simpa only [Nat.mul_pow,←Nat.mul_assoc] using h

theorem polynomial_charge (A L w n p m s base walk : Nat) (one : 1≤s)
    (a : A≤s) (l : L≤s) (wle : w+1≤s) (np : n≤p) (pm : p≤m) (ms : m+1≤s)
    (start : base≤60000000000000000*A^5*L^2+(400*(n+1)^2+16)*fee (parserWidth w))
    (each : walk≤(p*(14*p+96)+32)*fee (parserWidth w)) :
    base+walk≤100000000000000000*s^7 := by
  have f := fee_bound w s wle
  have n1 : n+1≤s := by omega
  have p1 : p≤s := by omega
  have s2 : 1≤s^2 := Nat.one_le_pow _ _ one
  have a2 : (n+1)^2≤s^2 := Nat.pow_le_pow_left n1 2
  have scale : 14*p+96≤110*s := by omega
  have prod : p*(14*p+96)≤110*s^2 := by
    have h := Nat.mul_le_mul p1 scale
    simpa only [Nat.mul_comm s (110*s),Nat.mul_assoc,Nat.pow_two] using h
  have sum : 400*(n+1)^2+16+(p*(14*p+96)+32)≤560*s^2 := by omega
  have big : 60000000000000000*A^5*L^2≤60000000000000000*s^7 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 60000000000000000 (Nat.pow_le_pow_left a 5))
      (Nat.pow_le_pow_left l 2)
    simpa only [Nat.mul_assoc,←Nat.pow_add] using h
  have small : (400*(n+1)^2+16+(p*(14*p+96)+32))*fee (parserWidth w)≤293601280*s^4 := by
    refine Nat.le_trans (Nat.mul_le_mul sum f) (Nat.le_of_eq ?_)
    rw [Nat.mul_mul_mul_comm,←Nat.pow_add]
  have s4 : s^4≤s^7 := by
    have h := Nat.mul_le_mul_left (s^4) (Nat.one_le_pow 3 _ one)
    simpa only [Nat.mul_one,←Nat.pow_add] using h
  rw [Nat.add_mul] at small
  omega

end Ohlc.StoredKeys





