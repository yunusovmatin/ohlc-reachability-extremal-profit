import NodePass.Leaf
set_option autoImplicit false
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier

def allWork {α : Type} (F : Nat) (f : α → BitWork Bool) : List α → BitWork Bool
  | [] => ⟨true,8*F⟩
  | x::xs =>
    let head := f x
    if head.value then
      let tail := allWork F f xs
      ⟨tail.value,head.bitOperations+tail.bitOperations+16*F⟩
    else ⟨false,head.bitOperations+16*F⟩

theorem all_work_value {α : Type} (F : Nat) (f : α → BitWork Bool) (xs : List α) :
    (allWork F f xs).value=xs.all (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : (f x).value=true
    · simpa only [allWork,List.all_cons,if_pos h,h,Bool.true_and] using ih
    · have no : (f x).value=false := by cases e : (f x).value <;> simp_all
      simp only [allWork,List.all_cons,if_neg h]
      rw [no]
      rfl

theorem all_work_cost {α : Type} (F B : Nat) (f : α → BitWork Bool)
    (bound : ∀ x,(f x).bitOperations≤B) (xs : List α) :
    (allWork F f xs).bitOperations≤xs.length*(B+16*F)+8*F := by
  induction xs with
  | nil => simp only [allWork,List.length_nil,Nat.zero_mul,Nat.zero_add]; omega
  | cons x xs ih =>
    have b := bound x
    simp only [allWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    split <;> dsimp only <;> omega

def keyWork {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (key : Ref n) : BitWork Bool :=
  let p := lookupWork w d cells key
  match p.value with
  | none => ⟨false,p.bitOperations⟩
  | some none => ⟨true,p.bitOperations⟩
  | some (some v) =>
    let r := check key v
    ⟨r.value,p.bitOperations+r.bitOperations⟩

attribute [local irreducible] lookupWork decodedLookup

theorem key_work_value {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (key : Ref n) :
    (keyWork w d cells check key).value=
      (match decodedLookup d cells key with
       | none => false
       | some none => true
       | some (some v) => (check key v).value) := by
  unfold keyWork
  dsimp only
  rw [lookup_work_value]
  cases decodedLookup d cells key with
  | none => rfl
  | some x => cases x <;> rfl

theorem key_work_cost {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (B : Nat)
    (bound : ∀ key v,(check key v).bitOperations≤B) (key : Ref n) :
    (keyWork w d cells check key).bitOperations≤(12*cells.length+136)*fee (parserWidth w)+B := by
  have h := lookup_work_cost w d cells key
  unfold keyWork
  dsimp only
  cases (lookupWork w d cells key).value with
  | none => exact Nat.le_trans h (Nat.le_add_right _ _)
  | some x =>
    cases x with
    | none => exact Nat.le_trans h (Nat.le_add_right _ _)
    | some v => exact Nat.add_le_add h (bound key v)

def walkWork {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (keys : List (Ref n)) : BitWork Bool :=
  allWork (fee (parserWidth w)) (keyWork w d cells check) keys

theorem walk_work_value {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (keys : List (Ref n)) :
    (walkWork w d cells check keys).value=keys.all (fun key =>
      match decodedLookup d cells key with
      | none => false
      | some none => true
      | some (some node) => (check key node).value) := by
  simp only [walkWork,all_work_value,key_work_value]

theorem walk_work_cost {n : Nat} (w d : Nat) (cells : List (Cell n))
    (check : Ref n → Node n (Ref n) → BitWork Bool) (B : Nat)
    (bound : ∀ key node,(check key node).bitOperations≤B) (keys : List (Ref n)) :
    (walkWork w d cells check keys).bitOperations≤
      keys.length*((12*cells.length+136)*fee (parserWidth w)+B+16*fee (parserWidth w))+8*fee (parserWidth w) :=
  all_work_cost _ _ _ (key_work_cost w d cells check B bound) keys

end Ohlc.NodePass

