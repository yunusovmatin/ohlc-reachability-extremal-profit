import Ohlc.BitPrices

set_option autoImplicit false
namespace Ohlc
namespace Bit
open Weighted Tropical Total

def Bounded (m : Nat) : Weight → Prop
  | .infinity => True
  | .finite z => z.natAbs≤m

def MatrixBound {n : Nat} (m : Nat) (A : Dense n) : Prop := ∀i j,Bounded m (entries A i j)

theorem bounded_mono {a b : Nat} (le : a≤b) {w : Weight} (h : Bounded a w) : Bounded b w := by
  cases w with
  | infinity => trivial
  | finite z => exact Nat.le_trans h le

theorem matrix_bound_mono {n a b : Nat} {A : Dense n} (le : a≤b) (h : MatrixBound a A) : MatrixBound b A :=
  fun i j => bounded_mono le (h i j)

theorem choose_bounded {m : Nat} {a b : Weight} (ha : Bounded m a) (hb : Bounded m b) :
    Bounded m (choose a b) := by
  cases a with
  | infinity => simpa only [choose_infinity_left] using hb
  | finite x =>
    cases b with
    | infinity => exact ha
    | finite y =>
      by_cases le : x≤y
      · have eq : min x y=x := by omega
        simpa only [choose,eq] using ha
      · have eq : min x y=y := by omega
        simpa only [choose,eq] using hb

theorem times_bounded {m r : Nat} {a b : Weight} (ha : Bounded m a) (hb : Bounded r b) :
    Bounded (m+r) (times a b) := by
  cases a with
  | infinity => trivial
  | finite x =>
    cases b with
    | infinity => trivial
    | finite y =>
      exact Nat.le_trans (Int.natAbs_add_le x y) (Nat.add_le_add ha hb)

theorem negate_bounded {m : Nat} {w : Weight} (h : Bounded m w) : Bounded m (negate w) := by
  cases w with
  | infinity => trivial
  | finite z => simpa only [negate,Bounded,Int.natAbs_neg] using h

theorem max_bounded {m : Nat} {a b : Weight} (ha : Bounded m a) (hb : Bounded m b) :
    Bounded m (maxChoose a b) :=
  negate_bounded (choose_bounded (negate_bounded ha) (negate_bounded hb))

theorem aggregate_bounded {α : Type} (m : Nat) (xs : List α) (f : α → Weight)
    (h : ∀x∈xs,Bounded m (f x)) : Bounded m (aggregate xs f) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact choose_bounded (h x List.mem_cons_self) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem dot_operands_bounded {n m r : Nat} (A B : Dense n) (ha : MatrixBound m A)
    (hb : MatrixBound r B) (i j : Fin n) (xs : List (Fin n)) :
    Bounded (m+r) (dotWork A B i j xs).value := by
  rw [dot_work_value]
  exact aggregate_bounded _ _ _ (fun k _ => times_bounded (ha i k) (hb k j))

theorem product_bounded {n m r : Nat} (A B : Dense n) (ha : MatrixBound m A)
    (hb : MatrixBound r B) : MatrixBound (m+r) (productWork A B).value := by
  intro i j
  rw [product_work_value,entries_product]
  exact aggregate_bounded _ _ _ (fun k _ => times_bounded (ha i k) (hb k j))

theorem identity_bounded (n : Nat) : MatrixBound 0 (identityWork n).value := by
  intro i j
  rw [identity_work_value]
  simp only [denseIdentity,entries_tabulate,identity]
  split <;> simp [Bounded]

theorem empty_bounded (n m : Nat) : MatrixBound m (emptyWork n).value := by
  intro i j
  rw [empty_work_value,entries_tabulate]
  trivial

theorem column_bounded {n m r : Nat} (A D : Dense n) (ha : MatrixBound m A)
    (hd : MatrixBound r D) (k i : Fin n) :
    Bounded (r+m) (columnWork A D k i (finWork n).value).value := by
  dsimp only [columnWork,chooseWork]
  apply choose_bounded
  · split <;> simp [Bounded]
  · exact dot_operands_bounded D A hd ha i k _

theorem fill_bounded {n m r : Nat} (A D : Dense n) (ha : MatrixBound m A)
    (hd : MatrixBound r D) (k : Fin n) : MatrixBound (r+m) (fillWork A D k).value := by
  intro i j
  rw [fill_work_value]
  simp only [Efficient.fillColumn,entries_tabulate]
  split
  · rw [←column_work_value]
    exact column_bounded A D ha hd k i
  · exact bounded_mono (by omega : r≤r+m) (hd i j)

theorem process_bounded {n m r : Nat} (A D : Dense n) (ha : MatrixBound m A)
    (hd : MatrixBound r D) (xs : List (Fin n)) :
    MatrixBound (r+xs.length*m) (processWork A xs D).value := by
  induction xs generalizing D r with
  | nil => simpa only [processWork,List.length_nil,Nat.zero_mul,Nat.add_zero] using hd
  | cons k ks ih =>
    have next := fill_bounded A D ha hd k
    have tail := ih (fillWork A D k).value next
    dsimp only [processWork]
    have eq : r+m+ks.length*m=r+(k::ks).length*m := by
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    rw [←eq]
    exact tail

theorem closure_bounded {n m : Nat} (A : Dense n) (labels : Vector Nat n) (ha : MatrixBound m A) :
    MatrixBound (n*m) (closureWork A labels).value := by
  have h := process_bounded A (emptyWork n).value ha (empty_bounded n 0)
    (sortWork labels (finWork n).value).value
  rw [sort_work_value,Efficient.sort_length,fin_work_length,Nat.zero_add] at h
  change MatrixBound (n*m) (processWork A (sortWork labels (finWork n).value).value (emptyWork n).value).value
  rw [sort_work_value]
  exact h

theorem closure_prefix_bounded {n m : Nat} (A : Dense n) (labels : Vector Nat n)
    (ha : MatrixBound m A) (pre post : List (Fin n))
    (split : (sortWork labels (finWork n).value).value=pre++post) :
    MatrixBound (n*m) (processWork A pre (emptyWork n).value).value := by
  have h := process_bounded A (emptyWork n).value ha (empty_bounded n 0) pre
  have length := congrArg List.length split
  rw [sort_work_value,Efficient.sort_length,fin_work_length,List.length_append] at length
  apply matrix_bound_mono (Nat.mul_le_mul_right m (show pre.length≤n by omega))
  simpa only [Nat.zero_add] using h

end Bit
end Ohlc
