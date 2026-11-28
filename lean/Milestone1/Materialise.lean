import Ohlc

set_option autoImplicit false
namespace Ohlc
namespace NumericalBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit

/-- Fixed-width binary-copy schedule: pointer/length/cursor arithmetic, one
    read and write, payload copy, allocation and control are charged per cell.
    This is an abstract binary schedule, not a native Array runtime claim. -/
def cellFee (q : Nat) : Nat := 128*(q+1)^2

def collect {α β : Type} (q : Nat) (enc : β → Nat) (f : α → BitWork β) :
    List α → BitWork (List β)
  | [] => ⟨[],cellFee q⟩
  | x::xs =>
    let head := f x
    let tail := collect q enc f xs
    ⟨head.value::tail.value,head.bitOperations+tail.bitOperations+
      enc head.value+cellFee q⟩

theorem collect_value {α β : Type} (q : Nat) (enc : β → Nat)
    (f : α → BitWork β) (xs : List α) :
    (collect q enc f xs).value=xs.map (fun x => (f x).value) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [collect,List.map_cons,ih]

theorem collect_length {α β : Type} (q : Nat) (enc : β → Nat)
    (f : α → BitWork β) (xs : List α) :
    (collect q enc f xs).value.length=xs.length := by
  rw [collect_value,List.length_map]

theorem fee_controls (q : Nat) : q≤cellFee q := by
  have h : q≤(q+1)^2 := by
    have h:=Nat.mul_le_mul_left q (show 1≤q+1 by omega)
    simp only [Nat.mul_one,Nat.pow_two,Nat.mul_add,Nat.mul_one] at *
    omega
  have h2:=Nat.mul_le_mul_right ((q+1)^2) (show 1≤128 by decide)
  simp only [Nat.one_mul] at h2
  exact Nat.le_trans h h2

theorem collect_bound {α β : Type} (q m : Nat) (enc : β → Nat)
    (f : α → BitWork β) (xs : List α)
    (cost : ∀x∈xs,(f x).bitOperations≤m)
    (width : ∀x∈xs,enc (f x).value≤q) :
    (collect q enc f xs).bitOperations≤xs.length*(m+2*cellFee q)+cellFee q := by
  have fee:=fee_controls q
  induction xs with
  | nil => simp [collect]
  | cons x xs ih =>
    have a:=cost x List.mem_cons_self
    have b:=width x List.mem_cons_self
    have tail:=ih (fun y hy=>cost y (List.mem_cons_of_mem x hy))
      (fun y hy=>width y (List.mem_cons_of_mem x hy))
    dsimp only [collect]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

/-- Charged list-to-array builder. Capacity is the measured list length.
    The buffer is allocated once; each item is copied once. -/
def packLoop {α : Type} (q : Nat) (enc : α → Nat) :
    List α → Array α → BitWork (Array α)
  | [],acc => ⟨acc,cellFee q⟩
  | x::xs,acc =>
    let next := acc.push x
    let tail := packLoop q enc xs next
    ⟨tail.value,tail.bitOperations+enc x+cellFee q⟩

theorem pack_loop_value {α : Type} (q : Nat) (enc : α → Nat)
    (xs : List α) (acc : Array α) :
    (packLoop q enc xs acc).value=xs.toArrayAux acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [packLoop,List.toArrayAux,ih]

theorem pack_loop_bound {α : Type} (q : Nat) (enc : α → Nat)
    (xs : List α) (acc : Array α) (width : ∀x∈xs,enc x≤q) :
    (packLoop q enc xs acc).bitOperations≤(2*xs.length+1)*cellFee q := by
  have fee:=fee_controls q
  induction xs generalizing acc with
  | nil => simp [packLoop]
  | cons x xs ih =>
    have w:=width x List.mem_cons_self
    have tail:=ih (acc.push x) (fun y hy=>width y (List.mem_cons_of_mem x hy))
    dsimp only [packLoop]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_one] at *
    omega

def pack {α : Type} (q : Nat) (enc : α → Nat) (xs : List α) : BitWork (Array α) :=
  let count:=lengthWork xs
  let body:=packLoop q enc xs (Array.mkEmpty count.value)
  ⟨body.value,body.bitOperations+(count.charge+count.value+2)*cellFee q⟩

theorem pack_value {α : Type} (q : Nat) (enc : α → Nat) (xs : List α) :
    (pack q enc xs).value=xs.toArray := by
  apply Array.ext'
  simp only [pack,pack_loop_value,Array.toArrayAux_eq]
  simp

theorem pack_bound {α : Type} (q : Nat) (enc : α → Nat)
    (xs : List α) (width : ∀x∈xs,enc x≤q) :
    (pack q enc xs).bitOperations≤(5*xs.length+5)*cellFee q := by
  have body:=pack_loop_bound q enc xs (Array.mkEmpty (lengthWork xs).value) width
  rw [length_value] at body
  dsimp only [pack]
  rw [length_charge,length_value]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at *
  omega

def indices (q n : Nat) : BitWork (List (Fin n)) :=
  let body:=finLoop n n (Nat.le_refl _) []
  ⟨body.value,(n+1)*cellFee q⟩

theorem indices_value (q n : Nat) : (indices q n).value=List.finRange n :=
  fin_work_value n

theorem indices_length (q n : Nat) : (indices q n).value.length=n := by
  rw [indices_value,List.length_finRange]

def row {n : Nat} (q : Nat) (f : Fin n → BitWork Weight)
    (xs : List (Fin n)) (all : xs=List.finRange n) : BitWork (Vector Weight n) :=
  let cells:=collect q wordWidth f xs
  let buffer:=pack q wordWidth cells.value
  let value : Vector Weight n:=⟨buffer.value,by
    change (pack q wordWidth (collect q wordWidth f xs).value).value.size=n
    rw [pack_value,List.size_toArray,collect_length,all,List.length_finRange]⟩
  ⟨value,cells.bitOperations+buffer.bitOperations+cellFee q⟩

theorem row_value {n : Nat} (q : Nat) (f : Fin n → BitWork Weight)
    (xs : List (Fin n)) (all : xs=List.finRange n) :
    (row q f xs all).value=Vector.ofFn (fun i=>(f i).value) := by
  apply Vector.ext
  intro i hi
  simp [row,pack_value,collect_value,all]

theorem row_bound {n : Nat} (q m : Nat) (f : Fin n → BitWork Weight)
    (xs : List (Fin n)) (all : xs=List.finRange n)
    (cost : ∀i,(f i).bitOperations≤m) (width : ∀i,wordWidth (f i).value≤q) :
    (row q f xs all).bitOperations≤n*m+(7*n+7)*cellFee q := by
  have cells:=collect_bound q m wordWidth f xs (fun i _=>cost i) (fun i _=>width i)
  have copied:=pack_bound q wordWidth (collect q wordWidth f xs).value (by
    intro w hw
    rw [collect_value] at hw
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hw
    exact width i)
  have len : xs.length=n:=by rw [all,List.length_finRange]
  rw [collect_length,len] at copied
  rw [len] at cells
  dsimp only [row]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm n 2,Nat.mul_left_comm n 5,Nat.mul_left_comm n 7] at *
  omega

/-- The outer buffer stores row references; row allocation and every weight
    copy are already charged by row. Outer copies therefore copy one handle. -/
def matrix {n : Nat} (q : Nat) (f : Fin n → Fin n → BitWork Weight) : BitWork (Dense n) :=
  let xs:=indices q n
  let rows:=collect q (fun _=>q) (fun i=>row q (f i) xs.value (indices_value q n)) xs.value
  let buffer:=pack q (fun _=>q) rows.value
  let value : Dense n:=⟨buffer.value,by
    change (pack q (fun _ : Vector Weight n=>q) (collect q (fun _=>q) (fun i=>row q (f i) (indices q n).value (indices_value q n)) (indices q n).value).value).value.size=n
    rw [pack_value,List.size_toArray,collect_length,indices_length]⟩
  ⟨value,xs.bitOperations+rows.bitOperations+buffer.bitOperations+cellFee q⟩

theorem matrix_value {n : Nat} (q : Nat) (f : Fin n → Fin n → BitWork Weight) :
    (matrix q f).value=tabulate (fun i j=>(f i j).value) := by
  apply Vector.ext
  intro i hi
  simp [matrix,pack_value,collect_value,indices_value,row_value,tabulate]

theorem matrix_bound {n : Nat} (q m : Nat) (f : Fin n → Fin n → BitWork Weight)
    (cost : ∀i j,(f i j).bitOperations≤m)
    (width : ∀i j,wordWidth (f i j).value≤q) :
    (matrix q f).bitOperations≤n*(n*m)+(7*n*n+15*n+8)*cellFee q := by
  have rows:=collect_bound q (n*m+(7*n+7)*cellFee q) (fun _ : Vector Weight n=>q)
    (fun i=>row q (f i) (indices q n).value (indices_value q n)) (indices q n).value
    (fun i _=>row_bound q m (f i) _ _ (cost i) (width i)) (fun _ _=>Nat.le_refl _)
  have packing:=pack_bound q (fun _ : Vector Weight n=>q)
    (collect q (fun _=>q) (fun i=>row q (f i) (indices q n).value (indices_value q n)) (indices q n).value).value
    (fun _ _=>Nat.le_refl _)
  rw [collect_length,indices_length] at packing
  rw [indices_length] at rows
  change (indices q n).bitOperations+_+_+cellFee q≤_
  change (n+1)*cellFee q+_+_+cellFee q≤_
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm n 2,Nat.mul_left_comm n 5,Nat.mul_left_comm n 7,Nat.mul_left_comm n 15] at *
  omega

end NumericalBit
end Ohlc
