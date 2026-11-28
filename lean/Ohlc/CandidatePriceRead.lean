import Ohlc.CandidateOrdinal
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

def priceAt {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Nat → BitWork Int
  | 0,_,_=>⟨0,4*fee q⟩
  | n+1,ptr,j=>
    let read:=getPrice H large ptr
    match j with
    | 0=>⟨read.value.1,read.bitOperations+6*fee q⟩
    | j+1=>
      let tail:=priceAt H large n read.value.2 j
      ⟨tail.value,read.bitOperations+tail.bitOperations+6*fee q⟩

theorem price_at_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr xs) (j : Nat) :
    (priceAt H large xs.length ptr j).value=(xs[j]?).getD 0 := by
  induction xs generalizing ptr j with
  | nil=>rfl
  | cons x xs ih=>
    have h:=price_list_head H large ptr x xs rep
    cases j with
    | zero=>exact h.1
    | succ j=>exact ih _ h.2 j

theorem price_at_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) (j : Nat) :
    (priceAt H large n ptr j).bitOperations≤(15*n+4)*fee q := by
  induction n generalizing ptr j with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    cases j with
    | zero=>dsimp only [priceAt]; rw [get_price_cost]; simp only [Nat.add_mul,Nat.mul_add]; omega
    | succ j=>
      have tail:=ih (getPrice H large ptr).value.2 j
      dsimp only [priceAt]; rw [get_price_cost]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢; omega

def storedLive {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) (j : Nat) : BitWork Live :=
  if j=0 then ⟨.waiting,4*fee q⟩ else
    let read:=priceAt H large n ptr (j-1)
    ⟨.active read.value,read.bitOperations+6*fee q⟩

theorem stored_live_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr xs) (j : Nat) :
    (storedLive H large xs.length ptr j).value=liveAt xs j := by
  dsimp only [storedLive,liveAt]
  split
  · rfl
  · rw [price_at_value H large xs ptr rep]

theorem stored_live_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) (j : Nat) :
    (storedLive H large n ptr j).bitOperations≤(15*n+10)*fee q := by
  have read:=price_at_cost H large n ptr (j-1)
  dsimp only [storedLive]; split <;> simp only [Nat.add_mul] at read ⊢ <;> omega

/-- Every advancing lookup step retains the represented critical-list suffix;
    neither semantic legality nor a typed critical list supplies runtime values. -/
theorem price_lookup_suffix {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (x : Int) (xs : List Int) (rep : PricesRep H large ptr (x::xs)) (j : Nat) :
    (getPrice H large ptr).value.1=x ∧ PricesRep H large (getPrice H large ptr).value.2 xs ∧
    (priceAt H large (xs.length+1) ptr (j+1)).value=(priceAt H large xs.length (getPrice H large ptr).value.2 j).value :=
  ⟨(price_list_head H large ptr x xs rep).1,(price_list_head H large ptr x xs rep).2,rfl⟩

end CandidateArena
end Ohlc
