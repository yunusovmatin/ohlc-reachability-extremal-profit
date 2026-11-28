import Ohlc.CacheParameters

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

structure CacheRefs (q : Nat) where
  prices : Word q
  parameters : Word q
  critical : Word q
  criticalCount : Word q
  deriving DecidableEq

def cacheField {q : Nat} (r : CacheRefs q) (i : Fin 4) : Word q :=
  match i.val with | 0=>r.prices | 1=>r.parameters | 2=>r.critical | _=>r.criticalCount

def cacheOffset {q : Nat} (large : 12<2^q) (i : Fin 4) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩

structure CacheNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (refs : CacheRefs q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=9
  length : (H.memory ptr ⟨1,by omega⟩).val=4
  fields : ∀i : Fin 4,H.memory ptr (cacheOffset large i)=cacheField refs i

def putCache {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    Action q (Word q) :=
  let stored:=allocate H ⟨9,by omega⟩ 4 (by omega) room (fun i=>⟨cacheField r i,2*fee q⟩)
  ⟨stored.value,stored.heap,stored.bitOperations+8*fee q⟩

theorem put_cache_next {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    (putCache H large r room).heap.next=H.next+1 := by dsimp only [putCache]; rw [allocate_next]

theorem put_cache_words {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    (putCache H large r room).heap.allocatedWords=H.allocatedWords+6 := by dsimp only [putCache]; rw [allocate_words]

theorem put_cache_extension {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    Extension H (putCache H large r room).heap := by
  dsimp only [putCache]
  exact allocate_extension H ⟨9,by omega⟩ 4 (by omega) room (fun i=>⟨cacheField r i,2*fee q⟩)

theorem put_cache_rep {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    CacheNode (putCache H large r room).heap large (putCache H large r room).value r := by
  dsimp only [putCache]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i; dsimp only [cacheOffset]; rw [allocate_payload]

theorem put_cache_cost {q : Nat} (H : Heap q) (large : 12<2^q) (r : CacheRefs q) (room : H.next+1<2^q) :
    (putCache H large r room).bitOperations≤40*fee q := by
  have a:=allocate_cost H ⟨9,by omega⟩ 4 (by omega) room (fun i=>⟨cacheField r i,2*fee q⟩)
    (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [putCache]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at a ⊢; omega

def getCache {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (CacheRefs q) :=
  let p:=readWord H ptr (cacheOffset large 0)
  let a:=readWord H ptr (cacheOffset large 1)
  let c:=readWord H ptr (cacheOffset large 2)
  let n:=readWord H ptr (cacheOffset large 3)
  ⟨⟨p.value,a.value,c.value,n.value⟩,p.bitOperations+a.bitOperations+c.bitOperations+n.bitOperations+8*fee q⟩

theorem get_cache_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (refs : CacheRefs q)
    (rep : CacheNode H large ptr refs) : (getCache H large ptr).value=refs := by
  have h0:=rep.fields 0; have h1:=rep.fields 1; have h2:=rep.fields 2; have h3:=rep.fields 3
  dsimp only [getCache,readWord]
  rw [h0,h1,h2,h3]; cases refs; rfl

theorem get_cache_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getCache H large ptr).bitOperations=12*fee q := by dsimp only [getCache,readWord]; omega

/-- Original Candle proof fields erase; four stored signed values determine
    every computational candle field, in the original order. -/
def candleFields (b : Candle) : Int × Int × Int × Int := (b.O,b.H,b.L,b.C)

def groupFour : List Int → List (Int × Int × Int × Int)
  | o::h::l::c::rest => (o,h,l,c)::groupFour rest
  | _ => []

theorem group_observed (bs : List Candle) : groupFour (observedPrices bs)=bs.map candleFields := by
  induction bs with
  | nil => rfl
  | cons b bs ih => change candleFields b::groupFour (observedPrices bs)=candleFields b::bs.map candleFields; rw [ih]

def CacheRep {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q) (ptr : Word q) (C : Cache I) : Prop :=
  ∃refs : CacheRefs q,CacheNode H large ptr refs ∧
    ParametersRep H large refs.parameters ⟨I.params.E,I.params.d,I.params.K,C.size,I.globalHigh⟩ ∧
    PricesRep H large refs.prices (observedPrices C.bars) ∧
    PricesRep H large refs.critical C.critical ∧ refs.criticalCount.val=C.critical.length

structure CacheFields where
  parameters : ParameterData
  bars : List (Int × Int × Int × Int)
  critical : List Int
  deriving DecidableEq,Repr

/-- Specification and inspection decoder only; never called by the actual
    constructor. Each list read is through the preserved charged inspector. -/
def decodedCache {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : CacheFields :=
  let refs:=(getCache H large ptr).value
  let params:=(getParameters H large refs.parameters).value
  let prices:=(inspectPrices H large (4*params.count) refs.prices).value
  let critical:=(inspectPrices H large refs.criticalCount.val refs.critical).value
  ⟨params,groupFour prices,critical⟩

def originalFields (I : Instance) (C : Cache I) : CacheFields :=
  ⟨⟨I.params.E,I.params.d,I.params.K,C.size,I.globalHigh⟩,C.bars.map candleFields,C.critical⟩

theorem decoded_cache_exact {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (C : Cache I) (rep : CacheRep I H large ptr C) : decodedCache H large ptr=originalFields I C := by
  obtain ⟨refs,header,params,prices,critical,count⟩:=rep
  dsimp only [decodedCache]
  rw [get_cache_value H large ptr refs header,get_parameters_value _ _ _ _ params]
  have len : 4*C.size=(observedPrices C.bars).length := by rw [observed_prices_length,C.bars_eq,C.size_eq]; rfl
  rw [len,inspect_prices_exact _ _ _ _ prices,count,
    inspect_prices_exact _ _ _ _ critical,group_observed]
  rfl

structure CacheHeaderStage {q : Nat} (H : Heap q) (large : 12<2^q) (refs : CacheRefs q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+6
  extended : Extension H result.heap
  represented : CacheNode result.heap large result.value refs
  charge : result.bitOperations≤40*fee q

def cacheHeaderStage {q : Nat} (H : Heap q) (large : 12<2^q) (refs : CacheRefs q) (room : H.next+1<2^q) :
    CacheHeaderStage H large refs :=
  ⟨putCache H large refs room,put_cache_next H large refs room,put_cache_words H large refs room,
    put_cache_extension H large refs room,put_cache_rep H large refs room,put_cache_cost H large refs room⟩

attribute [irreducible] cacheHeaderStage

end CacheArena
end Ohlc
