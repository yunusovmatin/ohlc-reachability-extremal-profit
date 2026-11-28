import Ohlc.ArenaRanks
import Ohlc.ArenaCodeStage

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

theorem actual_candidate_count (I : Instance) (C : Cache I) (c : Component) :
    (candidatesBits I C c).value.length≤1401*(N I+1)^3 := by
  rw [candidates_bits_value,candidates_work_value,candidates_agree]
  have h:=padded_cubic_bound I c
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  have eq : (N I+1)*((N I+1)*(N I+1))=(N I+1)^3 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
  rw [eq] at h
  omega

theorem actual_code_room (I : Instance) (b : Nat) (C : Cache I) (c : Component) :
    (emptyHeap (globalWidth I b)).next+(candidatesBits I C c).value.length<2^(globalWidth I b) := by
  have h:=actual_candidate_count I C c
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  change 1+(candidatesBits I C c).value.length<2^(globalWidth I b)
  omega

/-- Certified serializer specialized to the actual generated candidate list.
    Its charge field covers serialization; generatedCodes also charges the generator. -/
def generatedCodeStage (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    CodeStage (emptyHeap (globalWidth I b)) (global_large I b) (candidatesBits I C c).value :=
  codeStage (emptyHeap (globalWidth I b)) (global_large I b) (candidatesBits I C c).value
    (actual_codes_fit I b fit C c) (actual_code_room I b C c)

/-- Original charged candidate generator followed by charged word serialization.
    It assumes the preserved typed cache; it is not the full arena frontend. -/
def generatedCodes (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    Action (globalWidth I b) (Word (globalWidth I b)) :=
  let codes := candidatesBits I C c
  let stage := generatedCodeStage I b fit C c
  ⟨stage.result.value,stage.result.heap,codes.bitOperations+stage.result.bitOperations+4*fee (globalWidth I b)⟩

theorem generated_codes_cost (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (c : Component) :
    (generatedCodes I b fit C c).bitOperations≤
      2600000000000*(N I+1)^3*(combinedWidth I b)^2 := by
  have generation:=padded_generation_polynomial I b fit C c
  have store := (generatedCodeStage I b fit C c).charge
  have count:=actual_candidate_count I C c
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  have factor : 108*(candidatesBits I C c).value.length+8≤151316*(N I+1)^3 := by omega
  have scaled:=Nat.mul_le_mul factor (global_fee_linear I b)
  have eq : (151316*(N I+1)^3)*(16000000*(combinedWidth I b)^2)=
      2421056000000*(N I+1)^3*(combinedWidth I b)^2 := by
    simp only [Nat.mul_assoc,Nat.mul_left_comm ((N I+1)^3) 16000000 ((combinedWidth I b)^2)]
    omega
  rw [eq] at scaled
  dsimp only [generatedCodes]
  simp only [Nat.add_mul,Nat.mul_assoc] at store scaled generation ⊢
  omega

/-- Capacity for only the listed code/packet/matrix/rank subtrace, NOT for the
    unembedded cache/vertex/control pipeline. -/
theorem code_transfer_subtrace_capacity (I : Instance) (b m : Nat)
    (count : m≤1401*(N I+1)^3) : 6+4*m<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  omega

end Arena
end Ohlc
