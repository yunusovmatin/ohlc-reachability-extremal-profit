import Milestone1.Powers

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

def core {n : Nat} (q : Nat) (A U : Dense n) (labels : Vector Nat n)
    (start finish : Fin n) (t : Nat) : BitWork Weight :=
  let zero:=closure q A labels
  let power:=resource q zero.value U t
  let answer:=read q power.value start finish
  ⟨answer.value,zero.bitOperations+power.bitOperations+answer.bitOperations+cellFee q⟩

theorem core_value {n : Nat} (q : Nat) (A U : Dense n) (labels : Vector Nat n)
    (start finish : Fin n) (t : Nat) :
    (core q A U labels start finish t).value=(coreWork A U labels start finish t).value := by
  simp only [core,coreWork,read_value,readWork,resource_value,closure_value]

theorem core_accounting (n q s a b c : Nat)
    (ha : a≤50000*(n+1)^3*(q+1)^2)
    (hb : b≤40000*(n+1)^3*(s+1)*(q+1)^2)
    (hc : c≤256*(q+1)^2) :
    a+b+c+cellFee q≤100000*(n+1)^3*(s+1)*(q+1)^2 := by
  have one:=Nat.one_le_pow 3 (n+1) (show 0<n+1 by omega)
  have tail:=Nat.mul_le_mul_right (256*(q+1)^2) one
  have ctl:=control_allowance n q
  simp only [Nat.mul_add,Nat.add_mul,Nat.one_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm ((n+1)^3) 256] at tail
  omega

theorem core_bound {n m : Nat} (q K : Nat) (A U : Dense n) (labels : Vector Nat n)
    (ha : MatrixBound m A) (hu : MatrixBound m U)
    (data : natWidth (2*((K+1)*(n*m+m+n*m)))+2≤q)
    (address : natWidth n+1≤q) (quotaWidth : natWidth K≤q)
    (rankWidth : ∀i : Fin n,natWidth labels[i.val]≤q)
    (start finish : Fin n) (t : Nat) (small : t≤K) :
    (core q A U labels start finish t).bitOperations≤
      100000*(n+1)^3*(binaryDepth t+1)*(q+1)^2 := by
  let e:=(K+1)*(n*m+m+n*m)
  have blockE : n*m+m+n*m≤e:=by
    have h:=Nat.mul_le_mul_right (n*m+m+n*m) (show 1≤K+1 by omega)
    dsimp only [e]; omega
  have zeroData : natWidth ((n+1)*m)+2≤q := by
    have h:=nat_width_mono (show (n+1)*m≤2*e by
      rw [Nat.add_mul,Nat.one_mul]; omega)
    dsimp only [e] at h
    omega
  have zero:=closure_bound q A labels ha zeroData address rankWidth
  have zeroBound : MatrixBound (n*m) (closure q A labels).value:=by
    rw [closure_value]; exact closure_bounded A labels ha
  have power:=resource_bound q K _ U zeroBound hu data address quotaWidth t small
  have final:=resource_result_bound q K _ U zeroBound hu t small
  have finalData : natWidth e+2≤q:=by
    have h:=nat_width_mono (show e≤2*e by omega)
    dsimp only [e] at h ⊢
    omega
  have answer:=read_bound q _ final finalData address start finish
  exact core_accounting n q (binaryDepth t) _ _ _ zero power answer

end NumericalBit
end Ohlc
