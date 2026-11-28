import Ohlc.FrontendPriceNodes

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Frontend
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

def CandleFits (q : Nat) (c : Candle) : Prop :=
  Fits q (.finite c.O) ∧ Fits q (.finite c.H) ∧ Fits q (.finite c.L) ∧ Fits q (.finite c.C)

/-- The input adapter reads four signed fields and the input-list link. The
    per-candle 32-fee allowance includes these reads, copies and control.
    Nodes are constructed directly from the candle, not observedPrices. -/
def putCandle {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q) :
    {a : Action q (Word q) // a.heap.next=H.next+4} :=
  let c0:=putPrice H large c.C fits.2.2.2 tail (by omega)
  let l0:=putPrice c0.heap large c.L fits.2.2.1 c0.value (by
    have n:=put_price_next H large c.C fits.2.2.2 tail (by omega); dsimp only [c0]; omega)
  let h0:=putPrice l0.heap large c.H fits.2.1 l0.value (by
    have n:=put_price_next c0.heap large c.L fits.2.2.1 c0.value (by
      have n:=put_price_next H large c.C fits.2.2.2 tail (by omega); dsimp only [c0]; omega)
    dsimp only [l0]; rw [n]; dsimp only [c0]; rw [put_price_next]; omega)
  let o0:=putPrice h0.heap large c.O fits.1 h0.value (by
    dsimp only [h0]; rw [put_price_next]; dsimp only [l0]; rw [put_price_next]
    dsimp only [c0]; rw [put_price_next]; omega)
  ⟨⟨o0.value,o0.heap,c0.bitOperations+l0.bitOperations+h0.bitOperations+o0.bitOperations+32*fee q⟩,by
    dsimp only [o0]; rw [put_price_next]; dsimp only [h0]; rw [put_price_next]
    dsimp only [l0]; rw [put_price_next]; dsimp only [c0]; rw [put_price_next]⟩

theorem put_candle_extension {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q) :
    Extension H (putCandle H large c fits tail room).val.heap := by
  dsimp only [putCandle]
  exact extension_trans (extension_trans (extension_trans
    (put_price_extension H large c.C _ tail _) (put_price_extension _ large c.L _ _ _))
    (put_price_extension _ large c.H _ _ _)) (put_price_extension _ large c.O _ _ _)

theorem put_candle_words {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q) :
    (putCandle H large c fits tail room).val.heap.allocatedWords=H.allocatedWords+20 := by
  dsimp only [putCandle]; repeat rw [put_price_words]

theorem put_candle_rep {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q)
    (zs : List Int) (rep : PricesRep H large tail zs) :
    PricesRep (putCandle H large c fits tail room).val.heap large
      (putCandle H large c fits tail room).val.value (c.O::c.H::c.L::c.C::zs) := by
  dsimp only [putCandle]
  apply PricesRep.cons
  · exact put_price_rep _ large c.O _ _ _
  · exact finite_decode_encode _ c.O _
  · apply prices_rep_extension (put_price_extension _ large c.O _ _ _)
    apply PricesRep.cons
    · exact put_price_rep _ large c.H _ _ _
    · exact finite_decode_encode _ c.H _
    · apply prices_rep_extension (put_price_extension _ large c.H _ _ _)
      apply PricesRep.cons
      · exact put_price_rep _ large c.L _ _ _
      · exact finite_decode_encode _ c.L _
      · apply prices_rep_extension (put_price_extension _ large c.L _ _ _)
        apply PricesRep.cons
        · exact put_price_rep _ large c.C _ _ _
        · exact finite_decode_encode _ c.C _
        · exact prices_rep_extension (put_price_extension _ large c.C _ _ _) large tail zs rep

theorem put_candle_cost {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q) :
    (putCandle H large c fits tail room).val.bitOperations≤140*fee q := by
  let c0:=putPrice H large c.C fits.2.2.2 tail (by omega)
  have nc : c0.heap.next=H.next+1 := put_price_next _ _ _ _ _ _
  let l0:=putPrice c0.heap large c.L fits.2.2.1 c0.value (by rw [nc]; omega)
  have nl : l0.heap.next=c0.heap.next+1 := put_price_next _ _ _ _ _ _
  let h0:=putPrice l0.heap large c.H fits.2.1 l0.value (by rw [nl,nc]; omega)
  have nh : h0.heap.next=l0.heap.next+1 := put_price_next _ _ _ _ _ _
  let o0:=putPrice h0.heap large c.O fits.1 h0.value (by rw [nh,nl,nc]; omega)
  have cc : c0.bitOperations≤27*fee q := put_price_cost _ _ _ _ _ _
  have lc : l0.bitOperations≤27*fee q := put_price_cost _ _ _ _ _ _
  have hc : h0.bitOperations≤27*fee q := put_price_cost _ _ _ _ _ _
  have oc : o0.bitOperations≤27*fee q := put_price_cost _ _ _ _ _ _
  change c0.bitOperations+l0.bitOperations+h0.bitOperations+o0.bitOperations+32*fee q≤_
  omega

/- Keep the verified four-node implementation abstract in recursive input
    proofs; this attribute changes elaboration, not execution or semantics. -/
attribute [irreducible] putCandle

structure CandleStage {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+4
  words_eq : result.heap.allocatedWords=H.allocatedWords+20
  extended : Extension H result.heap
  represented : ∀zs,PricesRep H large tail zs →
    PricesRep result.heap large result.value (c.O::c.H::c.L::c.C::zs)
  charge : result.bitOperations≤140*fee q

def candleStage {q : Nat} (H : Heap q) (large : 12<2^q) (c : Candle)
    (fits : CandleFits q c) (tail : Word q) (room : H.next+4<2^q) : CandleStage H large c tail :=
  ⟨(putCandle H large c fits tail room).val,(putCandle H large c fits tail room).property,
    put_candle_words H large c fits tail room,put_candle_extension H large c fits tail room,
    put_candle_rep H large c fits tail room,put_candle_cost H large c fits tail room⟩

attribute [irreducible] candleStage

structure InputStage {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+4*bs.length
  words_eq : result.heap.allocatedWords=H.allocatedWords+20*bs.length
  extended : Extension H result.heap
  represented : PricesRep result.heap large result.value (observedPrices bs)
  charge : result.bitOperations≤(148*bs.length+4)*fee q

/-- Construct from input candles directly. All native observedPrices terms
    occur only in erased representation proofs. -/
def inputStage {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) : InputStage H large bs :=
  match bs with
  | [] => ⟨⟨zeroWord q,H,4*fee q⟩,by simp,by simp,extension_refl H,.nil,by simp⟩
  | c::cs =>
    let tail:=inputStage H large cs (fun x hx=>fits x (List.mem_cons_of_mem c hx))
      (by simp only [List.length_cons,Nat.mul_add] at room; omega)
    let head:=candleStage tail.result.heap large c (fits c List.mem_cons_self) tail.result.value (by
      rw [tail.next_eq]; simp only [List.length_cons,Nat.mul_add] at room; omega)
    ⟨⟨head.result.value,head.result.heap,tail.result.bitOperations+head.result.bitOperations+8*fee q⟩,
      by rw [head.next_eq,tail.next_eq]; simp only [List.length_cons,Nat.mul_add]; omega,
      by rw [head.words_eq,tail.words_eq]; simp only [List.length_cons,Nat.mul_add]; omega,
      extension_trans tail.extended head.extended,
      head.represented _ tail.represented,
      by have t:=tail.charge; have h:=head.charge
         simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] inputStage

theorem input_stage_rep {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) :
    PricesRep (inputStage H large bs fits room).result.heap large
      (inputStage H large bs fits room).result.value (observedPrices bs) :=
  (inputStage H large bs fits room).represented

theorem input_stage_cost {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) :
    (inputStage H large bs fits room).result.bitOperations≤(148*bs.length+4)*fee q :=
  (inputStage H large bs fits room).charge

theorem input_stage_next {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) :
    (inputStage H large bs fits room).result.heap.next=H.next+4*bs.length :=
  (inputStage H large bs fits room).next_eq

theorem input_stage_words {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) :
    (inputStage H large bs fits room).result.heap.allocatedWords=H.allocatedWords+20*bs.length :=
  (inputStage H large bs fits room).words_eq

theorem input_stage_extension {q : Nat} (H : Heap q) (large : 12<2^q) (bs : List Candle)
    (fits : ∀c∈bs,CandleFits q c) (room : H.next+4*bs.length<2^q) :
    Extension H (inputStage H large bs fits room).result.heap :=
  (inputStage H large bs fits room).extended

end Frontend
end Ohlc
