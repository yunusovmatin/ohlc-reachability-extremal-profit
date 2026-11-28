import Ohlc.VertexNodes

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def getFourClose {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Int × Word q) :=
  let a:=getPrice H large ptr
  let b:=getPrice H large a.value.2
  let c:=getPrice H large b.value.2
  let d:=getPrice H large c.value.2
  ⟨d.value,a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+8*fee q⟩

theorem four_close_rep {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (b : Candle) (bs : List Candle) (rep : PricesRep H large ptr (observedPrices (b::bs))) :
    (getFourClose H large ptr).value.1=b.C ∧
      PricesRep H large (getFourClose H large ptr).value.2 (observedPrices bs) := by
  change PricesRep H large ptr (b.O::b.H::b.L::b.C::observedPrices bs) at rep
  have a:=price_list_head H large ptr b.O _ rep
  have c:=price_list_head H large _ b.H _ a.2
  have d:=price_list_head H large _ b.L _ c.2
  have e:=price_list_head H large _ b.C _ d.2
  exact e

theorem four_close_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getFourClose H large ptr).bitOperations=44*fee q := by
  dsimp only [getFourClose]; repeat rw [get_price_cost]
  omega

def readClose {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Nat → Int → BitWork Int
  | 0,_,_,fallback => ⟨fallback,4*fee q⟩
  | n+1,ptr,i,fallback =>
    let head:=getFourClose H large ptr
    match i with
    | 0 => ⟨head.value.1,head.bitOperations+6*fee q⟩
    | i+1 => let tail:=readClose H large n head.value.2 i fallback
             ⟨tail.value,head.bitOperations+tail.bitOperations+6*fee q⟩

theorem read_close_value {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (ptr : Word q) (rep : PricesRep H large ptr (observedPrices bs)) (i : Nat) (fallback : Int) :
    (readClose H large bs.length ptr i fallback).value=((bs[i]?).map Candle.C).getD fallback := by
  induction bs generalizing ptr i with
  | nil => rfl
  | cons b bs ih =>
    have h:=four_close_rep H large ptr b bs rep
    cases i with
    | zero => exact h.1
    | succ i => exact ih _ h.2 i

theorem read_close_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) (i : Nat) (fallback : Int) :
    (readClose H large n ptr i fallback).bitOperations≤(50*n+4)*fee q := by
  induction n generalizing ptr i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    cases i with
    | zero =>
      dsimp only [readClose]; rw [four_close_cost]
      simp only [Nat.mul_add,Nat.add_mul]; omega
    | succ i =>
      have t:=ih (getFourClose H large ptr).value.2 i
      dsimp only [readClose]; rw [four_close_cost]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at t ⊢; omega

def readBoundary {q : Nat} (H : Heap q) (large : 12<2^q) (count : Nat) (ptr : Word q) : Nat → BitWork Int
  | 0 => let first:=getPrice H large ptr; ⟨first.value.1,first.bitOperations+6*fee q⟩
  | i+1 =>
    let first:=getFourClose H large ptr
    let close:=readClose H large count ptr i first.value.1
    ⟨close.value,first.bitOperations+close.bitOperations+6*fee q⟩

theorem boundary_stored_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (rep : PricesRep H large ptr (observedPrices I.bars)) (i : Nat) :
    (readBoundary H large (N I) ptr i).value=boundaryPrice I i := by
  cases i with
  | zero => exact (price_list_head H large ptr I.first.O _ rep).1
  | succ i =>
    have first:=four_close_rep H large ptr I.first I.rest rep
    dsimp only [readBoundary]
    rw [first.1]
    change (readClose H large I.bars.length ptr i I.first.C).value=_
    rw [read_close_value H large I.bars ptr rep i I.first.C]
    change ((I.bars[i]?).map Candle.C).getD I.first.C=((I.bars[i]?).getD I.first).C
    cases I.bars[i]? <;> rfl

theorem read_boundary_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) (i : Nat) :
    (readBoundary H large n ptr i).bitOperations≤(50*n+54)*fee q := by
  cases i with
  | zero => dsimp only [readBoundary]; rw [get_price_cost]; simp only [Nat.add_mul]; omega
  | succ i =>
    have t:=read_close_cost H large n ptr i (getFourClose H large ptr).value.1
    dsimp only [readBoundary]; rw [four_close_cost]
    simp only [Nat.add_mul] at t ⊢; omega

def equalPrice (q : Nat) (x y : Int) : BitWork Bool :=
  ⟨decide (x=y),school (intWidth x) (intWidth y)+4*fee q⟩

def storedMember {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Int → BitWork Bool
  | 0,_,_ => ⟨false,4*fee q⟩
  | n+1,ptr,x =>
    let head:=getPrice H large ptr
    let tail:=storedMember H large n head.value.2 x
    let eq:=equalPrice q x head.value.1
    ⟨eq.value || tail.value,head.bitOperations+tail.bitOperations+eq.bitOperations+6*fee q⟩

theorem stored_member_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr xs) (x : Int) :
    (storedMember H large xs.length ptr x).value=true ↔ x∈xs := by
  induction xs generalizing ptr with
  | nil => simp [storedMember]
  | cons y ys ih =>
    have h:=price_list_head H large ptr y ys rep
    dsimp only [storedMember,List.length_cons,equalPrice]
    rw [h.1]
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.mem_cons,ih _ h.2]

theorem stored_member_cost {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr xs) (x : Int) (xf : Fits q (.finite x))
    (all : ∀y∈xs,Fits q (.finite y)) :
    (storedMember H large xs.length ptr x).bitOperations≤(20*xs.length+4)*fee q := by
  induction xs generalizing ptr with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h:=price_list_head H large ptr y ys rep
    have t:=ih _ h.2 (fun z hz=>all z (List.mem_cons_of_mem y hz))
    have cmp:=fits_school_fee large x y xf (all y List.mem_cons_self)
    dsimp only [storedMember,List.length_cons,equalPrice]
    rw [get_price_cost,h.1]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at t ⊢; omega

end VertexArena
end Ohlc
