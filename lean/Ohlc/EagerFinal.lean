import Ohlc.EagerAddresses

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

def naturalCatalogue (I : Instance) (C : Cache I) (e : Code) : List Nat :=
  [C.size,I.params.K,resource e,0,1,2,3,4,8]++codeIndices e++(codeIndices e).map (fun i => i+1)

theorem natural_catalogue_width (I : Instance) (b : Nat) (C : Cache I) (e : Code)
    (fields : CodeFields I e) (i : Nat) (hi : i∈naturalCatalogue I C e) : natWidth i≤wordBudget I b := by
  have control : ∀n≤8,natWidth n≤wordBudget I b := by
    intro n hn
    have eight : natWidth 8≤4 := nat_width_at_power 8 3 (by decide)
    have bound := Nat.le_trans (nat_width_mono hn) eight
    dsimp only [wordBudget]; omega
  have count : natWidth C.size≤wordBudget I b := by
    rw [C.size_eq]; exact bounded_index_width I b _ (by omega)
  have quota : natWidth I.params.K≤wordBudget I b := by rw [quota_width]; dsimp only [wordBudget]; omega
  simp only [naturalCatalogue,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | mem | later
  · exact count
  · exact quota
  · exact resource_width I b e
  · exact control _ (by decide)
  · exact control _ (by decide)
  · exact control _ (by decide)
  · exact control _ (by decide)
  · exact control _ (by decide)
  · exact control _ (by decide)
  · exact bounded_index_width I b i (by have h := candidate_indices I e fields i mem; omega)
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp later
    exact bounded_index_width I b (j+1) (by have h := candidate_indices I e fields j hj; omega)

theorem padding_resource_preserved (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (t : Terminal) :
    (evaluateBits I C c pad (.padding t)).value.units=1 ∧
    (evaluateBits I C c pad (.padding t)).value.gain=0 ∧
    (evaluateBits I C c pad (.padding t)).value.origin=.terminal t ∧
    (evaluateBits I C c pad (.padding t)).value.destination=.terminal t := by
  rw [evaluate_bits_value]
  have fields := edge_fields I C c pad (.padding t)
  rw [fields.1,fields.2.1,fields.2.2.1,fields.2.2.2]
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- This is the final root for the standalone eager checker, NOT preparation. -/
theorem verified_eager_checker (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    (evaluateBits I C c pad e).value=(evaluateEdge I C c pad e).value ∧
    ((evaluateBits I C c pad e).value.allowed=true ↔ Bridge.Legal I c pad e) ∧
    (evaluateBits I C c pad e).bitOperations≤400000000*(N I+1)*(combinedWidth I b)^2 ∧
    (∀s∈integerCatalogue I C e,∀x∈s,intWidth x≤b+6) ∧
    (∀i∈naturalCatalogue I C e,natWidth i≤wordBudget I b) ∧
    (∀r i,CursorValid I C r i → natWidth (cursorCode r i)≤addressWidth I) := by
  have fields := measured_candidate_fields I C c e mem
  have checked := complete_eager_checker I b fit C c pad e mem
  exact ⟨checked.1,checked.2.1,checked.2.2.1,checked.2.2.2.1,
    fun i hi => natural_catalogue_width I b C e fields i hi,
    fun r i hi => checker_cursor_width I C r i hi⟩

end EagerBit
end Ohlc
