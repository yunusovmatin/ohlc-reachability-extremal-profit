import Ohlc.PreparationBound

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

def appendWork {α : Type} : List α → List α → Work (List α)
  | [],ys => ⟨ys,1⟩
  | x::xs,ys => let tail := appendWork xs ys; ⟨x::tail.value,tail.charge+2⟩
theorem append_value {α : Type} (xs ys : List α) : (appendWork xs ys).value=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appendWork,List.cons_append,ih]
theorem append_charge {α : Type} (xs ys : List α) : (appendWork xs ys).charge=2*xs.length+1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appendWork,List.length_cons,ih]; omega

def mapWork {α β : Type} (f : α → Work β) : List α → Work (List β)
  | [] => ⟨[],1⟩
  | x::xs => let head := f x; let tail := mapWork f xs; ⟨head.value::tail.value,head.charge+tail.charge+3⟩
theorem map_value {α β : Type} (f : α → Work β) (xs : List α) :
    (mapWork f xs).value=xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapWork,List.map_cons,ih]
theorem map_charge {α β : Type} (f : α → Work β) (xs : List α) (A : Nat)
    (bound : ∀ x∈xs, (f x).charge≤A) : (mapWork f xs).charge≤xs.length*(A+3)+1 := by
  induction xs with
  | nil => simp [mapWork]
  | cons x xs ih =>
    have head := bound x List.mem_cons_self
    have tail := ih (fun y hy => bound y (List.mem_cons_of_mem x hy))
    dsimp only [mapWork]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def flatWork {α β : Type} (f : α → Work (List β)) : List α → Work (List β)
  | [] => ⟨[],1⟩
  | x::xs =>
    let head := f x
    let tail := flatWork f xs
    let joined := appendWork head.value tail.value
    ⟨joined.value,head.charge+tail.charge+joined.charge+3⟩
theorem flat_value {α β : Type} (f : α → Work (List β)) (xs : List α) :
    (flatWork f xs).value=xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [flatWork,append_value,List.flatMap_cons,ih]
theorem flat_charge {α β : Type} (f : α → Work (List β)) (xs : List α) (A B : Nat)
    (body : ∀ x∈xs, (f x).charge≤A) (size : ∀ x∈xs, (f x).value.length≤B) :
    (flatWork f xs).charge≤xs.length*(A+2*B+4)+1 := by
  induction xs with
  | nil => simp [flatWork]
  | cons x xs ih =>
    have head := body x List.mem_cons_self
    have len := size x List.mem_cons_self
    have twice := Nat.mul_le_mul_left 2 len
    have tail := ih (fun y hy => body y (List.mem_cons_of_mem x hy)) (fun y hy => size y (List.mem_cons_of_mem x hy))
    dsimp only [flatWork]
    rw [append_charge]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def rangeLoop : Nat → List Nat → Work (List Nat)
  | 0,acc => ⟨acc,1⟩
  | n+1,acc => let tail := rangeLoop n (n::acc); ⟨tail.value,tail.charge+3⟩
theorem range_loop_value (n : Nat) (acc : List Nat) : (rangeLoop n acc).value=List.range.loop n acc := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp only [rangeLoop,List.range.loop,ih]
theorem range_loop_charge (n : Nat) (acc : List Nat) : (rangeLoop n acc).charge=3*n+1 := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih => simp only [rangeLoop,ih]; omega
def rangeWork (n : Nat) : Work (List Nat) := rangeLoop n []
theorem range_value (n : Nat) : (rangeWork n).value=List.range n := range_loop_value n []
theorem range_charge (n : Nat) : (rangeWork n).charge=3*n+1 := range_loop_charge n []

end Arithmetic
end Ohlc
