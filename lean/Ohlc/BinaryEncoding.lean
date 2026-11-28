import Ohlc.TropicalPower

set_option autoImplicit false

namespace Ohlc
namespace Tropical

/-- Least-significant-bit first, without a numeric-length loop. -/
def binaryDigits (t : Nat) : List Bool :=
  if h : t=0 then [] else decide (t%2=1) :: binaryDigits (t/2)
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def decodeDigits : List Bool → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+2*decodeDigits bs

theorem binary_digits_length (t : Nat) : (binaryDigits t).length=binaryDepth t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t
      rw [binaryDigits,dif_pos rfl,binary_depth_zero]
      rfl
    · have hs : t/2<t := Nat.div_lt_self (by omega) (by decide)
      rw [binaryDigits,dif_neg h0,List.length_cons,ih (t/2) hs,binary_depth_step t h0]

theorem decode_binary_digits (t : Nat) : decodeDigits (binaryDigits t)=t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases h0 : t=0
    · subst t; rw [binaryDigits,dif_pos rfl]; rfl
    · have hs : t/2<t := Nat.div_lt_self (by omega) (by decide)
      have half := ih (t/2) hs
      have hr := Nat.mod_lt t (by decide : 0<2)
      rw [binaryDigits,dif_neg h0]
      by_cases br : t%2=1
      · have hb : decide (t%2=1)=true := by simp [br]
        rw [hb]
        change 1+2*decodeDigits (binaryDigits (t/2))=t
        rw [half]
        omega
      · have hb : decide (t%2=1)=false := by simp [br]
        rw [hb]
        change 0+2*decodeDigits (binaryDigits (t/2))=t
        rw [half]
        omega

theorem binary_depth_encoding_bound (bs : List Bool) :
    binaryDepth (decodeDigits bs)≤bs.length := by
  induction bs with
  | nil => rw [decodeDigits,binary_depth_zero]; exact Nat.le_refl 0
  | cons b bs ih =>
    by_cases h0 : decodeDigits (b::bs)=0
    · rw [h0,binary_depth_zero]; exact Nat.zero_le _
    · have hd : decodeDigits (b::bs)/2=decodeDigits bs := by
        cases b <;> simp only [decodeDigits,Bool.false_eq_true,if_false,if_true] <;> omega
      rw [binary_depth_step _ h0,hd]
      simp only [List.length_cons]
      omega

theorem binary_count_input_length {n : Nat} (A : Dense n) (bs : List Bool) :
    (binaryPower A (decodeDigits bs)).products≤2*bs.length := by
  have hc := binary_product_count A (decodeDigits bs)
  have hb := binary_depth_encoding_bound bs
  omega

theorem quota_budget_count {n : Nat} (A : Dense n) (K : Nat) :
    (binaryPower A (K-1)).products≤2*(binaryDigits K).length ∧
      (binaryPower A K).products≤2*(binaryDigits K).length := by
  have a := binary_product_count A (K-1)
  have b := binary_product_count A K
  have hm := binary_depth_mono (show K-1≤K by omega)
  rw [binary_digits_length]
  omega

theorem minimum_resource_zero {n : Nat} (Z U : Dense n) :
    exactResourceMinimum Z U 0=Z := by simp only [exactResourceMinimum,if_true]

theorem maximum_resource_zero {n : Nat} (Z U : Dense n) :
    exactResourceMaximum Z U 0=Z := by simp only [exactResourceMaximum,if_true]

end Tropical
end Ohlc
