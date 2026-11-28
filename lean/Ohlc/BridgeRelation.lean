import Ohlc.RankedClosure

set_option autoImplicit false
namespace Ohlc
namespace Bridge
open Tropical

/-- A relation retains alternatives underneath a matrix entry; it is not MatrixWalk. -/
inductive RelWalk {n : Nat} (P : Fin n → Fin n → Int → Prop) :
    Fin n → Nat → Fin n → Int → Prop where
  | nil (i : Fin n) : RelWalk P i 0 i 0
  | cons {i k j t x y} (edge : P i k x) (tail : RelWalk P k t j y) :
      RelWalk P i (t+1) j (x+y)

theorem power_front {n : Nat} (A : Matrix n) (t : Nat) :
    power A (t+1)=product A (power A t) := by
  have h := power_add A 1 t
  simpa only [Nat.add_comm 1 t,power,product_identity_left] using h

theorem relation_power {n : Nat} (A : Matrix n) (P : Fin n → Fin n → Int → Prop)
    (repr : ∀ i j, Represents (A i j) (P i j)) (t : Nat) (i j : Fin n) :
    Represents (power A t i j) (RelWalk P i t j) := by
  induction t generalizing i j with
  | zero =>
    by_cases eq : i=j
    · subst j
      change Represents (identity n i i) _
      rw [identity,if_pos rfl]
      exact ⟨.nil i,fun z hz => by cases hz; omega⟩
    · change Represents (identity n i j) _
      rw [identity,if_neg eq]
      intro z hz
      cases hz
      exact eq rfl
  | succ t ih =>
    rw [power_front]
    have h := product_represents A (power A t) P (fun k j z => RelWalk P k t j z) repr ih i j
    apply represents_congr _ _ _ _ h
    intro z
    constructor
    · rintro ⟨k,x,y,hx,hy,rfl⟩
      exact .cons hx hy
    · intro walk
      cases walk with
      | cons edge tail => exact ⟨_,_,_,edge,tail,rfl⟩

end Bridge
end Ohlc
