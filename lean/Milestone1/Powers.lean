import Milestone1.ZeroClosure

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

def binary {n : Nat} (q : Nat) (A : Dense n) (t : Nat) : BitWork (Dense n) :=
  if h : t=0 then
    let init:=identity q n
    ⟨init.value,init.bitOperations+cellFee q⟩
  else
    let divided:=halfBits t
    let half:=binary q A divided.value
    let square:=product q half.value half.value
    let parity:=parityBits t
    if parity.value=0 then
      ⟨square.value,divided.bitOperations+half.bitOperations+square.bitOperations+
        parity.bitOperations+12*cellFee q⟩
    else
      let extra:=product q square.value A
      ⟨extra.value,divided.bitOperations+half.bitOperations+square.bitOperations+
        parity.bitOperations+extra.bitOperations+12*cellFee q⟩
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem binary_value {n : Nat} (q : Nat) (A : Dense n) (t : Nat) :
    (binary q A t).value=(binaryWork A t).value := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [binary,dif_pos rfl,binaryWork,dif_pos rfl]
      exact identity_value q n
    · have half:=ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      rw [binary,dif_neg zero,binaryWork,dif_neg zero]
      dsimp only [halfBits,parityBits]
      by_cases even : t%2=0 <;> simp only [even,if_true,if_false,product_value,half]

theorem control_allowance (n q : Nat) :
    14*cellFee q≤1792*((n+1)^3*(q+1)^2) := by
  have one:=Nat.one_le_pow 3 (n+1) (show 0<n+1 by omega)
  have h:=Nat.mul_le_mul_right (1792*(q+1)^2) one
  unfold cellFee
  simp only [Nat.one_mul] at h
  calc
    _=1792*(q+1)^2:=by grind
    _≤(n+1)^3*(1792*(q+1)^2):=h
    _=_:=by ac_rfl

theorem binary_accounting (n q s c d e ctl : Nat)
    (hc : c≤20000*(n+1)^3*(s+1)*(q+1)^2)
    (hd : d≤6000*(n+1)^3*(q+1)^2)
    (he : e≤6000*(n+1)^3*(q+1)^2)
    (hctl : ctl≤14*cellFee q) :
    c+d+e+ctl≤20000*(n+1)^3*(s+2)*(q+1)^2 := by
  have bound:=Nat.le_trans hctl (control_allowance n q)
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm ((n+1)^3) 2] at *
  omega

theorem binary_empty_accounting (n q c : Nat)
    (hc : c≤5000*(n+1)^2*(q+1)^2) :
    c+cellFee q≤20000*(n+1)^3*(0+1)*(q+1)^2 := by
  have inc:=Nat.pow_le_pow_right (show 0<n+1 by omega) (by decide : 2≤3)
  have scaled:=Nat.mul_le_mul_right ((q+1)^2) (Nat.mul_le_mul_left 5000 inc)
  have allowance:=control_allowance n q
  have small : cellFee q≤1792*((n+1)^3*(q+1)^2):=by omega
  simp only [Nat.zero_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem binary_bound {n m : Nat} (q T : Nat) (A : Dense n) (ha : MatrixBound m A)
    (data : natWidth (2*((T+1)*m))+2≤q) (address : natWidth n+1≤q)
    (quotaWidth : natWidth T≤q) (t : Nat) (small : t≤T) :
    (binary q A t).bitOperations≤20000*(n+1)^3*(binaryDepth t+1)*(q+1)^2 := by
  have positive : 3≤q:=by have h:=nat_width_positive (2*((T+1)*m)); omega
  have commonData : natWidth ((T+1)*m+(T+1)*m)+2≤q:=by
    simpa only [Nat.two_mul] using data
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [binary,dif_pos rfl,binary_depth_zero]
      exact binary_empty_accounting n q _ (identity_bound q n positive)
    · have hhalf:=ih (t/2) (Nat.div_lt_self (by omega) (by decide)) (by omega)
      have stage:=binary_intermediates_bounded A ha T t small
      have hsquare:=product_bound q (binary q A (t/2)).value (binary q A (t/2)).value
        (by rw [binary_value]; exact stage.2.2.1) (by rw [binary_value]; exact stage.2.2.1)
        commonData address
      have hextra:=product_bound q (product q (binary q A (t/2)).value (binary q A (t/2)).value).value A
        (by rw [product_value,binary_value]; exact stage.2.2.2.1) stage.1 commonData address
      have tWidth:=Nat.le_trans (nat_width_mono small) quotaWidth
      have ctl : (halfBits t).bitOperations+(parityBits t).bitOperations+12*cellFee q≤14*cellFee q := by
        have fee:=fee_controls q
        change 4*(natWidth t+1)+4*(natWidth t+1)+12*cellFee q≤_
        unfold cellFee at *
        have sq : q+1≤(q+1)^2:=by
          have h:=Nat.mul_le_mul_left (q+1) (show 1≤q+1 by omega)
          simpa only [Nat.mul_one,Nat.pow_two] using h
        omega
      rw [binary,dif_neg zero,binary_depth_step t zero]
      dsimp only [halfBits,parityBits]
      rw [show binaryDepth (t/2)+1+1=binaryDepth (t/2)+2 by omega]
      by_cases even : t%2=0
      · rw [if_pos even]
        have h:=binary_accounting n q (binaryDepth (t/2)) _ _ 0 _ hhalf hsquare
          (Nat.zero_le _) ctl
        dsimp only [halfBits,parityBits] at h
        simpa only [Nat.zero_add,Nat.add_zero,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
      · rw [if_neg even]
        have h:=binary_accounting n q (binaryDepth (t/2)) _ _ _ _ hhalf hsquare hextra ctl
        dsimp only [halfBits,parityBits] at h
        simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h

def resource {n : Nat} (q : Nat) (Z U : Dense n) (t : Nat) : BitWork (Dense n) :=
  if t=0 then ⟨Z,cellFee q⟩ else
    let left:=product q Z U
    let block:=product q left.value Z
    let answer:=binary q block.value t
    ⟨answer.value,left.bitOperations+block.bitOperations+answer.bitOperations+2*cellFee q⟩

theorem resource_value {n : Nat} (q : Nat) (Z U : Dense n) (t : Nat) :
    (resource q Z U t).value=(resourceWork Z U t).value := by
  by_cases zero : t=0 <;> simp only [resource,resourceWork,zero,if_true,if_false,
    binary_value,product_value]

theorem resource_accounting (n q s a b c : Nat)
    (ha : a≤6000*(n+1)^3*(q+1)^2)
    (hb : b≤6000*(n+1)^3*(q+1)^2)
    (hc : c≤20000*(n+1)^3*(s+1)*(q+1)^2) :
    a+b+c+2*cellFee q≤40000*(n+1)^3*(s+1)*(q+1)^2 := by
  have ctl:=control_allowance n q
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem resource_bound {n z m : Nat} (q T : Nat) (Z U : Dense n)
    (hz : MatrixBound z Z) (hu : MatrixBound m U)
    (data : natWidth (2*((T+1)*(z+m+z)))+2≤q)
    (address : natWidth n+1≤q) (quotaWidth : natWidth T≤q)
    (t : Nat) (small : t≤T) :
    (resource q Z U t).bitOperations≤40000*(n+1)^3*(binaryDepth t+1)*(q+1)^2 := by
  let e:=(T+1)*(z+m+z)
  have ze : z≤e:=by
    have h:=Nat.mul_le_mul_right (z+m+z) (show 1≤T+1 by omega)
    dsimp only [e]; omega
  have me : m≤e:=by
    have h:=Nat.mul_le_mul_right (z+m+z) (show 1≤T+1 by omega)
    dsimp only [e]; omega
  have common : natWidth (e+e)+2≤q:=by simpa only [Nat.two_mul,e] using data
  by_cases zero : t=0
  · subst t
    rw [resource,if_pos rfl,binary_depth_zero]
    have h:=control_allowance n q
    change cellFee q≤_
    simp only [Nat.zero_add,Nat.mul_one,Nat.mul_assoc] at *
    omega
  · have left:=product_bound q Z U (matrix_bound_mono ze hz) (matrix_bound_mono me hu) common address
    have leftBound:=product_bounded Z U hz hu
    have leftE : z+m≤e:=by
      have h:=Nat.mul_le_mul_right (z+m+z) (show 1≤T+1 by omega)
      dsimp only [e]; omega
    have block:=product_bound q (product q Z U).value Z
      (by rw [product_value]; exact matrix_bound_mono leftE leftBound)
      (matrix_bound_mono ze hz) common address
    have blockBound : MatrixBound (z+m+z) (product q (product q Z U).value Z).value:=by
      rw [product_value,product_value]
      exact product_bounded (productWork Z U).value Z leftBound hz
    have power:=binary_bound q T _ blockBound data address quotaWidth t small
    rw [resource,if_neg zero]
    exact resource_accounting n q (binaryDepth t) _ _ _ left block power

theorem resource_result_bound {n z m : Nat} (q T : Nat) (Z U : Dense n)
    (hz : MatrixBound z Z) (hu : MatrixBound m U) (t : Nat) (small : t≤T) :
    MatrixBound ((T+1)*(z+m+z)) (resource q Z U t).value := by
  rw [resource_value]
  have h:=resource_result_bounded Z U hz hu t
  have count:=Nat.mul_le_mul_right (z+m+z) small
  have limit : z+t*(z+m+z)≤(T+1)*(z+m+z):=by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  exact matrix_bound_mono limit h

end NumericalBit
end Ohlc
