import Ohlc.CandidateRoot
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

structure Quad where
  O : Int
  H : Int
  L : Int
  C : Int
  deriving DecidableEq,Repr

def ofCandle (c : Candle) : Quad := ⟨c.O,c.H,c.L,c.C⟩

def getQuad {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Quad × Word q) :=
  let o:=getPrice H large ptr
  let h:=getPrice H large o.value.2
  let l:=getPrice H large h.value.2
  let c:=getPrice H large l.value.2
  ⟨(⟨o.value.1,h.value.1,l.value.1,c.value.1⟩,c.value.2),
    o.bitOperations+h.bitOperations+l.bitOperations+c.bitOperations+16*fee q⟩

theorem quad_head {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) (b : Candle) (bs : List Candle)
    (rep : PricesRep H large p (observedPrices (b::bs))) :
    (getQuad H large p).value.1=ofCandle b ∧ PricesRep H large (getQuad H large p).value.2 (observedPrices bs) := by
  change PricesRep H large p (b.O::b.H::b.L::b.C::observedPrices bs) at rep
  have o:=price_list_head H large p _ _ rep
  have h:=price_list_head H large _ _ _ o.2
  have l:=price_list_head H large _ _ _ h.2
  have c:=price_list_head H large _ _ _ l.2
  exact ⟨by simp only [getQuad,ofCandle,o.1,h.1,l.1,c.1],c.2⟩

theorem get_quad_cost {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q) :
    (getQuad H large p).bitOperations=52*fee q := by
  dsimp only [getQuad]; simp only [get_price_cost]; omega

def scanQuad {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Nat → Quad → BitWork Quad
  | 0,_,_,fallback=>⟨fallback,12*fee q⟩
  | n+1,p,i,fallback=>
    let head:=getQuad H large p
    match i with
    | 0=>⟨head.value.1,head.bitOperations+12*fee q⟩
    | i+1=>let tail:=scanQuad H large n head.value.2 i fallback
           ⟨tail.value,head.bitOperations+tail.bitOperations+12*fee q⟩

theorem scan_quad_value {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle) (p : Word q)
    (rep : PricesRep H large p (observedPrices bs)) (i : Nat) (fallback : Quad) :
    (scanQuad H large bs.length p i fallback).value=((bs[i]?).map ofCandle).getD fallback := by
  induction bs generalizing p i with
  | nil=>rfl
  | cons b bs ih=>
    have h:=quad_head H large p b bs rep
    cases i with
    | zero=>exact h.1
    | succ i=>exact ih _ h.2 i

theorem scan_quad_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (p : Word q) (i : Nat) (fallback : Quad) :
    (scanQuad H large n p i fallback).bitOperations≤(64*n+12)*fee q := by
  induction n generalizing p i with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    cases i with
    | zero=>dsimp only [scanQuad]; rw [get_quad_cost]; simp only [Nat.add_mul,Nat.mul_add]; omega
    | succ i=>
      have t:=ih (getQuad H large p).value.2 i
      dsimp only [scanQuad]; rw [get_quad_cost]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at t ⊢; omega

def readQuad {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (i : Nat) : BitWork Quad :=
  let fallback:=getQuad H large ctx.refs.prices
  let scan:=scanQuad H large ctx.parameters.count ctx.refs.prices i fallback.value.1
  ⟨scan.value,fallback.bitOperations+scan.bitOperations+12*fee q⟩

theorem read_quad_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : (readQuad H large ctx i).value=ofCandle (bar I i) := by
  have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  have first:=quad_head H large ctx.refs.prices I.first I.rest rep.2.1
  dsimp only [readQuad]; rw [n,first.1]
  change (scanQuad H large I.bars.length ctx.refs.prices i (ofCandle I.first)).value=_
  rw [scan_quad_value H large I.bars _ rep.2.1]
  change ((I.bars[i]?).map ofCandle).getD (ofCandle I.first)=ofCandle ((I.bars[i]?).getD I.first)
  cases I.bars[i]? <;> rfl

def certify (x : Quad) (valid : ∃c : Candle,ofCandle c=x) : Candle :=
  ⟨x.O,x.H,x.L,x.C,
    by obtain ⟨c,h⟩:=valid; rw [←h]; exact c.open_bounds,
    by obtain ⟨c,h⟩:=valid; rw [←h]; exact c.close_bounds⟩

def readCandle (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : BitWork Candle :=
  let raw:=readQuad H large ctx i
  ⟨certify raw.value ⟨bar I i,(read_quad_value I H large ctx rep i).symm⟩,raw.bitOperations+16*fee q⟩

theorem read_candle_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : (readCandle I H large ctx rep i).value=bar I i := by
  dsimp only [readCandle]
  have eq:=read_quad_value I H large ctx rep i
  have same : ∀x (v : ∃c,ofCandle c=x),x=ofCandle (bar I i) → certify x v=bar I i := by
    intro x v h; cases h; rfl
  exact same _ _ eq

theorem read_candle_cost (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (i : Nat) : (readCandle I H large ctx rep i).bitOperations≤(64*N I+92)*fee q := by
  have cost:=scan_quad_cost H large ctx.parameters.count ctx.refs.prices i (getQuad H large ctx.refs.prices).value.1
  have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  dsimp only [readCandle,readQuad]; rw [n] at cost; rw [get_quad_cost,n]
  simp only [Nat.add_mul,Nat.mul_assoc] at cost ⊢; omega

def parameters (I : Instance) {q : Nat} (ctx : Context q) (rep : ctx.parameters=originalParameters I) : Params :=
  ⟨ctx.parameters.E,ctx.parameters.d,ctx.parameters.K,
    by rw [rep]; exact I.params.distance_pos,
    by rw [rep]; exact I.params.quota_pos⟩

theorem parameters_value (I : Instance) {q : Nat} (ctx : Context q) (rep : ctx.parameters=originalParameters I) :
    parameters I ctx rep=I.params := by
  have ext : ∀ (P Q : Params),P.E=Q.E → P.d=Q.d → P.K=Q.K → P=Q := by
    intro P Q; cases P; cases Q; intro e d k; cases e; cases d; cases k; rfl
  apply ext
  · exact congrArg ParameterData.E rep
  · exact congrArg ParameterData.d rep
  · exact congrArg ParameterData.K rep

end StoredEager
end Ohlc
