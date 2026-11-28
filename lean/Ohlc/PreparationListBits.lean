import Ohlc.PreparationCacheRoot

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

def Dominates {α : Type} (F : Nat) (old : Work α) (next : BitWork α) : Prop :=
  next.value=old.value ∧ next.bitOperations≤F*old.charge

def appendBits {α : Type} (enc : α → Nat) (a : Nat) : List α → List α → BitWork (List α)
  | [],ys => ⟨ys,a+2⟩
  | x::xs,ys => consBits enc a x (appendBits enc a xs ys)

theorem append_bits_value {α : Type} (enc : α → Nat) (a : Nat) (xs ys : List α) :
    (appendBits enc a xs ys).value=xs++ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [appendBits,consBits,List.cons_append,ih]

theorem append_bits_bound {α : Type} (enc : α → Nat) (a F : Nat) (base : a+2≤F) (xs ys : List α)
    (cells : ∀x∈xs,enc x+4*a+4≤F) : (appendBits enc a xs ys).bitOperations≤F*(xs.length+1) := by
  induction xs with
  | nil => simpa only [appendBits,List.length_nil,Nat.zero_add,Nat.mul_one] using base
  | cons x xs ih =>
    have head := cells x List.mem_cons_self
    have tail := ih (fun y hy => cells y (List.mem_cons_of_mem x hy))
    dsimp only [appendBits,consBits]
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one] at tail ⊢
    omega

def literalBits {α : Type} (enc : α → Nat) (a : Nat) (xs : List α) : BitWork (List α) :=
  let copied := appendBits enc a xs []
  ⟨copied.value,copied.bitOperations+natSum xs (fun x => enc x+4*a+4)⟩

theorem literal_bits_value {α : Type} (enc : α → Nat) (a : Nat) (xs : List α) :
    (literalBits enc a xs).value=xs := by simp only [literalBits,append_bits_value,List.append_nil]

theorem literal_bits_sim {α : Type} (enc : α → Nat) (a F : Nat) (base : a+2≤F) (xs : List α)
    (cells : ∀x∈xs,enc x+4*a+4≤F) : Dominates F (literal xs) (literalBits enc a xs) := by
  have copy := append_bits_bound enc a F base xs [] cells
  have initial := nat_sum_bound xs (fun x => enc x+4*a+4) F cells
  refine ⟨literal_bits_value enc a xs,?_⟩
  dsimp only [literalBits]
  rw [literal_charge]
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at copy ⊢
  rw [Nat.mul_comm xs.length F] at initial
  rw [Nat.mul_left_comm F 2 xs.length]
  omega

def mapBits {α β : Type} (enc : β → Nat) (a : Nat) (f : α → BitWork β) : List α → BitWork (List β)
  | [] => ⟨[],a+2⟩
  | x::xs =>
    let head := f x
    let tail := mapBits enc a f xs
    let result := consBits enc a head.value tail
    ⟨result.value,head.bitOperations+result.bitOperations+2*a+2⟩

theorem map_bits_value {α β : Type} (enc : β → Nat) (a : Nat) (f : α → BitWork β) (xs : List α) :
    (mapBits enc a f xs).value=xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mapBits,consBits,List.map_cons,ih]

theorem map_bits_sim {α β : Type} (enc : β → Nat) (a F : Nat) (base : 4*a+4≤F)
    (f : α → Work β) (g : α → BitWork β) (xs : List α)
    (body : ∀x∈xs,Dominates F (f x) (g x))
    (cells : ∀x∈xs,enc (g x).value+4*a+4≤F) :
    Dominates F (mapWork f xs) (mapBits enc a g xs) := by
  induction xs with
  | nil =>
    constructor
    · rfl
    · dsimp only [mapBits,mapWork]; omega
  | cons x xs ih =>
    have head := body x List.mem_cons_self
    have cell := cells x List.mem_cons_self
    have tail := ih (fun y hy => body y (List.mem_cons_of_mem x hy)) (fun y hy => cells y (List.mem_cons_of_mem x hy))
    constructor
    · simp only [mapBits,mapWork,consBits,head.1,tail.1]
    · dsimp only [mapBits,mapWork,consBits]
      have h := head.2
      have t := tail.2
      simp only [Nat.mul_add] at ⊢
      omega

def flatBits {α β : Type} (enc : β → Nat) (a : Nat) (f : α → BitWork (List β)) : List α → BitWork (List β)
  | [] => ⟨[],a+2⟩
  | x::xs =>
    let head := f x
    let tail := flatBits enc a f xs
    let joined := appendBits enc a head.value tail.value
    ⟨joined.value,head.bitOperations+tail.bitOperations+joined.bitOperations+4*a+4⟩

theorem flat_bits_value {α β : Type} (enc : β → Nat) (a : Nat) (f : α → BitWork (List β)) (xs : List α) :
    (flatBits enc a f xs).value=xs.flatMap (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [flatBits,append_bits_value,List.flatMap_cons,ih]

theorem flat_bits_sim {α β : Type} (enc : β → Nat) (a F : Nat) (base : 4*a+4≤F)
    (f : α → Work (List β)) (g : α → BitWork (List β)) (xs : List α)
    (body : ∀x∈xs,Dominates F (f x) (g x))
    (cells : ∀x∈xs,∀y∈(g x).value,enc y+4*a+4≤F) :
    Dominates F (flatWork f xs) (flatBits enc a g xs) := by
  induction xs with
  | nil =>
    constructor
    · rfl
    · dsimp only [flatBits,flatWork]; omega
  | cons x xs ih =>
    have head := body x List.mem_cons_self
    have tail := ih (fun y hy => body y (List.mem_cons_of_mem x hy))
      (fun y hy => cells y (List.mem_cons_of_mem x hy))
    have joined := append_bits_bound enc a F (by omega) (g x).value (flatBits enc a g xs).value (cells x List.mem_cons_self)
    constructor
    · simp only [flatBits,flatWork,append_bits_value,append_value,head.1,tail.1]
    · dsimp only [flatBits,flatWork]
      rw [append_charge]
      rw [head.1] at joined
      have h := head.2
      have t := tail.2
      simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at joined ⊢
      rw [head.1,Nat.mul_left_comm F 2 (f x).value.length]
      omega

end PrepareBit
end Ohlc
