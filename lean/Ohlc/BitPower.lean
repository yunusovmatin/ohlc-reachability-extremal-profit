import Ohlc.BitMatrix

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

theorem binary_result_bounded {n m : Nat} (A : Dense n) (ha : MatrixBound m A) (t : Nat) :
    MatrixBound (t*m) (binaryWork A t).value := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [binaryWork,dif_pos rfl]
      simpa only [Nat.zero_mul] using identity_bounded n
    · have before := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      have square := product_bounded (binaryWork A (t/2)).value (binaryWork A (t/2)).value before before
      have extra := product_bounded
        (productWork (binaryWork A (t/2)).value (binaryWork A (t/2)).value).value A square ha
      rw [binaryWork,dif_neg zero]
      dsimp only
      by_cases even : t%2=0
      · rw [if_pos even]
        have count : t=t/2+t/2 := by omega
        have size := congrArg (fun q => q*m) count
        simp only [Nat.add_mul] at size
        rw [size]
        exact square
      · rw [if_neg even]
        have count : t=t/2+t/2+1 := by omega
        have size := congrArg (fun q => q*m) count
        simp only [Nat.add_mul,Nat.one_mul] at size
        rw [size]
        exact extra

/-- Simultaneously covers all possible recursive binary arguments, and the
    square/odd-product temporaries at each of them; it does not use final P&L. -/
theorem binary_intermediates_bounded {n m : Nat} (A : Dense n) (ha : MatrixBound m A)
    (T s : Nat) (small : s≤T) :
    MatrixBound ((T+1)*m) A ∧
    MatrixBound ((T+1)*m) (binaryWork A s).value ∧
    MatrixBound ((T+1)*m) (binaryWork A (s/2)).value ∧
    MatrixBound ((T+1)*m)
      (productWork (binaryWork A (s/2)).value (binaryWork A (s/2)).value).value ∧
    (s%2=1 → MatrixBound ((T+1)*m)
      (productWork (productWork (binaryWork A (s/2)).value (binaryWork A (s/2)).value).value A).value) := by
  have result := binary_result_bounded A ha s
  have half := binary_result_bounded A ha (s/2)
  have square := product_bounded (binaryWork A (s/2)).value (binaryWork A (s/2)).value half half
  have extra := product_bounded
    (productWork (binaryWork A (s/2)).value (binaryWork A (s/2)).value).value A square ha
  have a : m≤(T+1)*m := by
    have h := Nat.mul_le_mul_right m (show 1≤T+1 by omega)
    simpa only [Nat.one_mul] using h
  have r : s*m≤(T+1)*m := Nat.mul_le_mul_right m (by omega)
  have q : (s/2)*m≤(T+1)*m := Nat.mul_le_mul_right m (by omega)
  have p : (s/2)*m+(s/2)*m≤(T+1)*m := by
    have h := Nat.mul_le_mul_right m (show s/2+s/2≤T+1 by omega)
    simpa only [Nat.add_mul] using h
  refine ⟨matrix_bound_mono a ha,matrix_bound_mono r result,matrix_bound_mono q half,
    matrix_bound_mono p square,?_⟩
  intro odd
  have count : s/2+s/2+1≤T+1 := by omega
  have h := Nat.mul_le_mul_right m count
  simp only [Nat.add_mul,Nat.one_mul] at h
  apply matrix_bound_mono _ extra
  simpa only [Nat.add_mul,Nat.one_mul] using h

theorem resource_result_bounded {n z m : Nat} (Z U : Dense n) (hz : MatrixBound z Z)
    (hu : MatrixBound m U) (t : Nat) :
    MatrixBound (z+t*(z+m+z)) (resourceWork Z U t).value := by
  by_cases zero : t=0
  · subst t
    simpa only [resourceWork,if_true,Nat.zero_mul,Nat.add_zero] using hz
  · have left := product_bounded Z U hz hu
    have block := product_bounded (productWork Z U).value Z left hz
    have power := binary_result_bounded (productWork (productWork Z U).value Z).value block t
    rw [resourceWork,if_neg zero]
    exact matrix_bound_mono (by omega : t*(z+m+z)≤z+t*(z+m+z)) power

theorem zuz_intermediates_bounded {n z m : Nat} (Z U : Dense n) (hz : MatrixBound z Z)
    (hu : MatrixBound m U) :
    MatrixBound (z+m) (productWork Z U).value ∧
    MatrixBound (z+m+z) (productWork (productWork Z U).value Z).value := by
  have left := product_bounded Z U hz hu
  exact ⟨left,product_bounded (productWork Z U).value Z left hz⟩

theorem zero_and_unit_adjacency_bounded (I : Instance) (b : Nat) (h : InputFits I b)
    (c : Component) (pad neg : Bool) (r : Nat) :
    MatrixBound (3*(2^b)) (tabulate (Bridge.adjacency I c pad neg r)) := by
  intro i j
  rw [entries_tabulate]
  cases value : Bridge.adjacency I c pad neg r i j with
  | infinity => trivial
  | finite w =>
    have represented := Bridge.adjacency_represents I c pad neg r i j
    rw [value] at represented
    obtain ⟨e,legal,_,_,_,eq⟩ := represented.1
    have bound := legal_edge_magnitude I b h c pad e legal
    rw [eq]
    cases neg <;> simpa only [Bridge.sign,Bool.false_eq_true,if_false,if_true,Int.natAbs_neg,Bounded] using bound

end Bit
end Ohlc
