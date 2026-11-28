import Ohlc.StoredEagerReads
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

def member {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Int → BitWork Bool
  | 0,_,_=>⟨false,4*fee q⟩
  | n+1,p,x=>
    let node:=getPrice H large p
    let eq:=equalPrice q x node.value.1
    if eq.value then ⟨true,node.bitOperations+eq.bitOperations+6*fee q⟩ else
      let tail:=member H large n node.value.2 x
      ⟨tail.value,node.bitOperations+eq.bitOperations+tail.bitOperations+6*fee q⟩

theorem member_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int) (p : Word q)
    (rep : PricesRep H large p xs) (x : Int) (a : Nat) :
    (member H large xs.length p x).value=(EagerBit.memberBits a x xs).value := by
  induction xs generalizing p with
  | nil=>rfl
  | cons y ys ih=>
    have h:=price_list_head H large p y ys rep
    dsimp only [member,EagerBit.memberBits,equalPrice,List.length_cons]
    rw [h.1]
    by_cases eq:x=y
    · simp only [eq,decide_true,if_true]
    · simp only [eq,decide_false,if_false]; exact ih _ h.2

theorem member_cost {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int) (p : Word q)
    (rep : PricesRep H large p xs) (x : Int) (xf : Fits q (.finite x))
    (all : ∀y∈xs,Fits q (.finite y)) : (member H large xs.length p x).bitOperations≤(20*xs.length+4)*fee q := by
  induction xs generalizing p with
  | nil=>exact Nat.le_refl _
  | cons y ys ih=>
    have h:=price_list_head H large p y ys rep
    have tail:=ih _ h.2 (fun z hz=>all z (List.mem_cons_of_mem y hz))
    have cmp:=fits_school_fee large x y xf (all y List.mem_cons_self)
    dsimp only [member,List.length_cons,equalPrice]
    rw [get_price_cost,h.1]
    split <;> simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢ <;> omega

def boundary {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (i : Nat) : BitWork Int :=
  let p:=readBoundary H large ctx.parameters.count ctx.refs.prices i
  ⟨p.value,p.bitOperations+12*fee q⟩

theorem boundary_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : (boundary H large ctx i).value=boundaryPrice I i := by
  dsimp only [boundary]
  have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  rw [n]; exact boundary_stored_value I H large ctx.refs.prices rep.2.1 i

theorem boundary_cost (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : (boundary H large ctx i).bitOperations≤(50*N I+66)*fee q := by
  have cost:=read_boundary_cost H large ctx.parameters.count ctx.refs.prices i
  have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  dsimp only [boundary]; rw [n] at cost ⊢
  simp only [Nat.add_mul,Nat.mul_assoc] at cost ⊢; omega

theorem candle_typed (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (i : Nat) :
    (readCandle I H large ctx rep i).value=(EagerBit.barBits I C i).value := by
  rw [read_candle_value,EagerBit.bar_bits_value,bar_at_value]

theorem boundary_typed (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (C : Cache I) (i : Nat) :
    (boundary H large ctx i).value=(EagerBit.boundaryBits I C i).value := by
  rw [boundary_value I H large ctx rep i,EagerBit.boundary_bits_value,Preparation.boundary_value]

end StoredEager
end Ohlc
