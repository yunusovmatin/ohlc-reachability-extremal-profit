import Ohlc.EagerCatalogue

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

/-- Acceptance is not called by evaluateEdge; the graph resource count is
    accepted after a walk. This helper keeps that distinction explicit. -/
def quotaBits (a : Nat) (P : Params) (c : Component) : BitWork Nat :=
  let result := budget P c
  let arithmetic := match c with
    | .markedLive => school (natWidth P.K) (natWidth 1)
    | _ => 0
  ⟨result,arithmetic+4*natFieldBits P.K+4*natFieldBits result+12*a+32⟩

def acceptanceOp : Component → Compare
  | .markedLive | .markedNonloss => .le
  | _ => .eq

def acceptanceBits (a : Nat) (P : Params) (c : Component) (completed : Nat) : BitWork Bool :=
  let q := quotaBits a P c
  let test := testBits a (.nats (acceptanceOp c) completed q.value)
  ⟨test.value,q.bitOperations+test.bitOperations+12*a+32⟩

theorem quota_bits_value (a : Nat) (P : Params) (c : Component) : (quotaBits a P c).value=budget P c := rfl

theorem acceptance_bits_value (a : Nat) (P : Params) (c : Component) (completed : Nat) :
    (acceptanceBits a P c completed).value=true ↔ accepts P c completed := by
  cases c <;> simp only [acceptanceBits,test_bits_value,testValue,natCompare,acceptanceOp,quota_bits_value,
    accepts,budget,decide_eq_true_eq]

theorem quota_width_bound (P : Params) (c : Component) : natWidth (budget P c)≤natWidth P.K := by
  cases c <;> first | exact Nat.le_refl _ | exact nat_width_mono (Nat.sub_le _ _)

theorem quota_bits_bound (a w : Nat) (positive : 1≤w) (address : a≤w) (P : Params)
    (kw : natWidth P.K≤w) (c : Component) : (quotaBits a P c).bitOperations≤200*w^2 := by
  have qw := Nat.le_trans (quota_width_bound P c) kw
  have one : natWidth 1≤w := by rw [natural_one_width]; exact positive
  have primitive := school_linear_bound _ _ w positive kw one
  have sq := square_controls w positive
  cases c <;> dsimp only [quotaBits,natFieldBits] at qw ⊢ <;> omega

theorem acceptance_bits_bound (a : Nat) (P : Params) (c : Component) (completed : Nat) :
    (acceptanceBits a P c completed).bitOperations≤
      1000*(natWidth P.K+natWidth completed+a+1)^2 := by
  let w := natWidth P.K+natWidth completed+a+1
  have positive : 1≤w := by dsimp [w]; omega
  have address : a≤w := by dsimp [w]; omega
  have kw : natWidth P.K≤w := by dsimp [w]; omega
  have cw : natWidth completed≤w := by dsimp [w]; omega
  have qw := Nat.le_trans (quota_width_bound P c) kw
  have q := quota_bits_bound a w positive address P kw c
  have test := test_bits_bound a w address positive (.nats (acceptanceOp c) completed (quotaBits a P c).value)
    (by intro x hx; contradiction)
    (by intro x hx; simp only [testNats,List.mem_cons,List.not_mem_nil,or_false,quota_bits_value] at hx
        rcases hx with rfl | rfl <;> assumption)
  have sq := square_controls w positive
  dsimp only [acceptanceBits]
  change _≤1000*w^2
  simp only [testNodes,Nat.mul_one] at test
  omega

/-- At all accepted counts, only binary quota width is needed, never K steps. -/
theorem accepted_count_width (P : Params) (c : Component) (completed : Nat) (ok : accepts P c completed) :
    natWidth completed≤natWidth P.K := by
  apply nat_width_mono
  cases c <;> dsimp only [accepts] at ok <;> omega

end EagerBit
end Ohlc
