import Ohlc.EagerAcceptance

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

/-- Object-relative cursor encodings for the standalone checker interface.
    These are not absolute addresses in the complete graph-preparation heap. -/
inductive AddressRegion where
  | candles | critical | local

def regionTag : AddressRegion → Nat
  | .candles => 0
  | .critical => 1
  | .local => 2

def cursorCode (r : AddressRegion) (offset : Nat) : Nat := 4*offset+regionTag r

def CursorValid (I : Instance) (C : Cache I) : AddressRegion → Nat → Prop
  | .candles,i => i≤N I
  | .critical,i => i≤C.critical.length
  | .local,i => i≤N I+C.critical.length+1024

theorem cursor_code_injective (r s : AddressRegion) (i j : Nat) (h : cursorCode r i=cursorCode s j) :
    r=s ∧ i=j := by
  cases r <;> cases s <;> dsimp only [cursorCode,regionTag] at h <;> (try constructor <;> first | rfl | omega)

theorem checker_cursor_width (I : Instance) (C : Cache I) (r : AddressRegion) (i : Nat)
    (valid : CursorValid I C r i) : natWidth (cursorCode r i)≤addressWidth I := by
  have critical := critical_linear I C
  have count := count_power_bound I
  have positive : 1≤2^(countLog I) := Nat.one_le_pow _ _ (by decide)
  have bound : cursorCode r i≤2^(countLog I+13) := by
    rw [Nat.pow_add]
    simp only [Nat.reducePow]
    cases r <;> dsimp only [CursorValid,cursorCode,regionTag] at valid ⊢ <;> omega
  have width := nat_width_at_power _ _ bound
  dsimp only [addressWidth]
  omega

theorem recursive_lookup_index_width (I : Instance) (b initial current : Nat)
    (start : initial≤N I+1) (decreasing : current≤initial) : natWidth current≤wordBudget I b :=
  bounded_index_width I b current (by omega)

end EagerBit
end Ohlc
