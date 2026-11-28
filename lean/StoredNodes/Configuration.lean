import StoredNodes.Operands
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Weighted WitnessCertificate GuardedVerifier Tropical

def digits (t count : Nat) : Nat :=
  if z : t=0 then count else digits (t/2) (count+1)
termination_by t
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digits_exact (t count : Nat) : digits t count=count+binaryDepth t := by
  induction t using Nat.strongRecOn generalizing count with
  | ind t ih =>
    by_cases z : t=0
    · subst t
      rw [digits,binaryDepth,dif_pos rfl,dif_pos rfl,Nat.add_zero]
    · rw [digits,binaryDepth,dif_neg z,dif_neg z]
      have half := Nat.div_lt_self (show 0<t by omega) (by decide : 1<2)
      rw [ih _ half]
      omega

theorem digits_candle_count (I : Instance) : binaryDepth (N I)=countLog I := by
  have pos : 0<N I := Nat.zero_lt_of_lt (show 0<(I.first::I.rest).length by simp)
  unfold countLog Total.ceilLog2
  rw [if_neg (by omega),Nat.add_sub_cancel,binary_depth_log,if_neg (by omega)]

/-- The configured word width is computed once. A read-only input traversal
    counts candles and the two loops halve the count and the quota. -/
def configuration (I : Instance) (b : Nat) : BitWork Nat :=
  let len := Preparation.lengthWork I.rest
  let candle := digits (len.value+1) 0
  let quota := digits I.params.K 0
  let width := 16*(b+quota+candle+4)
  ⟨width,(len.charge+8*(candle+quota+2)+32)*fee (width+1)⟩

theorem configuration_value (I : Instance) (b : Nat) : (configuration I b).value=globalWidth I b := by
  simp only [configuration,Preparation.length_value,digits_exact,Nat.zero_add,globalWidth,combinedWidth,
    Total.ceil_log2_quota]
  change 16*(b+binaryDepth I.params.K+binaryDepth (N I)+4)=_
  rw [digits_candle_count]

theorem configuration_cost (I : Instance) (b : Nat) :
    (configuration I b).bitOperations≤(2*(N I+1)+8*(globalWidth I b+1)+48)*fee (globalWidth I b+1) := by
  have dep := configuration_value I b
  change 16*(b+digits I.params.K 0+digits ((Preparation.lengthWork I.rest).value+1) 0+4)=_ at dep
  change ((Preparation.lengthWork I.rest).charge+8*(digits ((Preparation.lengthWork I.rest).value+1) 0+
    digits I.params.K 0+2)+32)*fee ((configuration I b).value+1)≤_
  rw [configuration_value,Preparation.length_charge]
  have n : N I=I.rest.length+1 := rfl
  apply Nat.mul_le_mul_right
  omega

end Ohlc.StoredNodes

