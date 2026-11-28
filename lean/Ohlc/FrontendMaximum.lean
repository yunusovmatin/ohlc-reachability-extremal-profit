import Ohlc.FrontendInput

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Frontend
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

def maximumList (base : Int) : List Int → Int
  | [] => base
  | z::zs => max z (maximumList base zs)

/-- All price values come from getPrice reads. The native list appearing in
    scan_maximum_value is a proof-only invariant, not a runtime input. -/
def scanMaximum {q : Nat} (H : Heap q) (large : 12<2^q) :
    Nat → Word q → Int → BitWork Int
  | 0,_,base => ⟨base,4*fee q⟩
  | n+1,ptr,base =>
    let head:=getPrice H large ptr
    let tail:=scanMaximum H large n head.value.2 base
    ⟨max head.value.1 tail.value,head.bitOperations+tail.bitOperations+9*fee q⟩

theorem scan_maximum_value {q : Nat} (H : Heap q) (large : 12<2^q) (zs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr zs) (base : Int) :
    (scanMaximum H large zs.length ptr base).value=maximumList base zs := by
  induction zs generalizing ptr with
  | nil => rfl
  | cons z zs ih =>
    have head:=price_list_head H large ptr z zs rep
    dsimp only [scanMaximum,List.length_cons,maximumList]
    rw [head.1,ih _ head.2]

theorem scan_maximum_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat)
    (ptr : Word q) (base : Int) :
    (scanMaximum H large n ptr base).bitOperations=(18*n+4)*fee q := by
  induction n generalizing ptr with
  | zero => simp only [scanMaximum,Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    dsimp only [scanMaximum]
    rw [get_price_cost,ih]
    simp only [Nat.mul_add,Nat.add_mul]; omega

theorem maximum_observed (base : Int) (bs : List Candle) :
    maximumList base (observedPrices bs)=maxHigh base bs := by
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    change max c.O (max c.H (max c.L (max c.C (maximumList base (observedPrices cs)))))=_
    rw [ih]
    have a:=c.open_bounds; have d:=c.close_bounds
    dsimp only [maxHigh]
    omega

theorem maximum_initial (I : Instance) :
    maximumList I.first.H (observedPrices I.bars)=I.globalHigh := by
  rw [maximum_observed]
  change max I.first.H (maxHigh I.first.H I.rest)=maxHigh I.first.H I.rest
  have h:=max_high_base I.first.H I.rest
  omega

def countInput (q : Nat) : List Candle → BitWork Nat
  | [] => ⟨0,2*fee q⟩
  | _::cs => let tail:=countInput q cs
             ⟨tail.value+1,tail.bitOperations+3*fee q⟩

theorem count_input_value (q : Nat) (bs : List Candle) : (countInput q bs).value=bs.length := by
  induction bs with
  | nil => rfl
  | cons c cs ih => dsimp only [countInput]; rw [ih]; rfl

theorem count_input_cost (q : Nat) (bs : List Candle) :
    (countInput q bs).bitOperations=(3*bs.length+2)*fee q := by
  induction bs with
  | nil => simp only [countInput,List.length_nil,Nat.mul_zero,Nat.zero_add]
  | cons c cs ih =>
    dsimp only [countInput]; rw [ih]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul]; omega

theorem input_price_fits (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∀c∈I.bars,CandleFits (globalWidth I b) c := by
  intro c hc
  have exp:=global_width_covers_price I b
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show b≤globalWidth I b by omega)
  have all : ∀z∈[c.O,c.H,c.L,c.C],Fits (globalWidth I b) (.finite z) := by
    intro z hz
    have h:=input_observed_magnitude I b fit z (List.mem_flatMap.mpr ⟨c,hc,hz⟩)
    exact Nat.lt_of_lt_of_le h pow
  exact ⟨all _ (by simp),all _ (by simp),all _ (by simp),all _ (by simp)⟩

theorem input_arena_room (I : Instance) (b : Nat) :
    (emptyHeap (globalWidth I b)).next+4*I.bars.length<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have p:=Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤3 by decide)
  simp only [Nat.pow_one] at p
  change 1+4*N I<2^(globalWidth I b)
  omega

/-- Partial frontend: source encoding, stored observed-price list and an
    actual stored traversal computing the global high. It is not Cache I. -/
def observeInput (I : Instance) (b : Nat) (fit : InputFits I b) :
    Action (globalWidth I b) (Word (globalWidth I b) × Int) :=
  let q:=globalWidth I b
  let count:=countInput q I.bars
  let stored:=inputStage (emptyHeap q) (global_large I b) I.bars
    (input_price_fits I b fit) (input_arena_room I b)
  let high:=scanMaximum stored.result.heap (global_large I b) (4*count.value) stored.result.value I.first.H
  ⟨(stored.result.value,high.value),stored.result.heap,
    count.bitOperations+stored.result.bitOperations+high.bitOperations+12*fee q⟩

theorem observe_heap (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).heap=(inputStage (emptyHeap (globalWidth I b)) (global_large I b)
      I.bars (input_price_fits I b fit) (input_arena_room I b)).result.heap :=
  congrArg Action.heap (observeInput.eq_def I b fit)

theorem observe_value (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).value=
      ((inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
        (input_price_fits I b fit) (input_arena_room I b)).result.value,
      (scanMaximum (inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
        (input_price_fits I b fit) (input_arena_room I b)).result.heap (global_large I b)
        (4*(countInput (globalWidth I b) I.bars).value)
        (inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
          (input_price_fits I b fit) (input_arena_room I b)).result.value I.first.H).value) :=
  congrArg Action.value (observeInput.eq_def I b fit)

theorem observe_cost (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).bitOperations=
      (countInput (globalWidth I b) I.bars).bitOperations+
      (inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
        (input_price_fits I b fit) (input_arena_room I b)).result.bitOperations+
      (scanMaximum (inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
        (input_price_fits I b fit) (input_arena_room I b)).result.heap (global_large I b)
        (4*(countInput (globalWidth I b) I.bars).value)
        (inputStage (emptyHeap (globalWidth I b)) (global_large I b) I.bars
          (input_price_fits I b fit) (input_arena_room I b)).result.value I.first.H).bitOperations+
      12*fee (globalWidth I b) :=
  congrArg Action.bitOperations (observeInput.eq_def I b fit)

theorem observed_input_rep (I : Instance) (b : Nat) (fit : InputFits I b) :
    PricesRep (observeInput I b fit).heap (global_large I b) (observeInput I b fit).value.1
      (observedPrices I.bars) := by
  rw [observe_heap,observe_value]
  exact input_stage_rep _ _ _ _ _

theorem observed_input_high (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).value.2=I.globalHigh := by
  rw [observe_value]
  dsimp only
  rw [count_input_value,←observed_prices_length]
  rw [scan_maximum_value _ _ _ _ (input_stage_rep _ _ _ _ _),maximum_initial]

theorem observed_input_next (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).heap.next=1+4*N I := by
  rw [observe_heap,input_stage_next]
  rfl

theorem observed_input_words (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).heap.allocatedWords=20*N I := by
  rw [observe_heap,input_stage_words]
  simp only [emptyHeap,Nat.zero_add,N]

theorem observed_input_cost_raw (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).bitOperations≤(223*N I+22)*fee (globalWidth I b) := by
  have h:=input_stage_cost (emptyHeap (globalWidth I b)) (global_large I b) I.bars
    (input_price_fits I b fit) (input_arena_room I b)
  rw [observe_cost,count_input_cost,scan_maximum_cost,count_input_value]
  change _≤(223*I.bars.length+22)*fee (globalWidth I b)
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at h ⊢
  omega

theorem observed_input_bit_bound (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).bitOperations≤3600000000*(N I+1)*(combinedWidth I b)^2 := by
  have raw:=observed_input_cost_raw I b fit
  have f:=global_fee_linear I b
  have a : 223*N I+22≤225*(N I+1) := by omega
  have mul:=Nat.mul_le_mul a f
  calc
    _≤(223*N I+22)*Storage.fee (globalWidth I b) := raw
    _≤(225*(N I+1))*(16000000*(combinedWidth I b)^2) := mul
    _=(225*16000000)*(N I+1)*(combinedWidth I b)^2 := by ac_rfl
    _=3600000000*(N I+1)*(combinedWidth I b)^2 := rfl

end Frontend
end Ohlc
