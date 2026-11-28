import Ohlc.FrontendMaximum

set_option autoImplicit false
namespace Ohlc
namespace Frontend
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

structure TypedInputs (I : Instance) (c : Component) where
  cache : Cache I
  indexed : IndexedFront I c

/-- Explicit typed dependency boundary. This constructs both typed inputs,
    including endpoint lookups, but does not purport to be arena-backed. -/
def typedInputs (I : Instance) (b : Nat) (c : Component) : BitWork (TypedInputs I c) :=
  let cache:=cacheBits I
  let indexed:=indexFront I b cache.value c
  ⟨⟨cache.value,indexed.value⟩,cache.bitOperations+indexed.bitOperations⟩

theorem typed_cache_exact (I : Instance) (b : Nat) (c : Component) :
    (typedInputs I b c).value.cache=(buildCache I).value := cache_bits_value I

theorem typed_vertices_exact (I : Instance) (b : Nat) (c : Component) :
    (typedInputs I b c).value.indexed.vertices=Bridge.vertices I :=
  (indexFront I b (cacheBits I).value c).value.agrees

theorem typed_start_exact (I : Instance) (b : Nat) (c : Component) :
    (typedInputs I b c).value.indexed.vertices[(typedInputs I b c).value.indexed.start.val]=sourceVertex :=
  index_front_start I b (cacheBits I).value c

theorem typed_finish_exact (I : Instance) (b : Nat) (c : Component) :
    (typedInputs I b c).value.indexed.vertices[(typedInputs I b c).value.indexed.finish.val]=.terminal c.terminal :=
  index_front_finish I b (cacheBits I).value c

theorem typed_inputs_bound (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) :
    (typedInputs I b c).bitOperations≤21008000000*(N I+1)^4*(combinedWidth I b)^2 := by
  have cache:=cache_bit_polynomial I b fit
  have indexed:=index_front_polynomial I b fit (cacheBits I).value c
  have raised:=Nat.mul_le_mul_right ((combinedWidth I b)^2)
    (raise_degree (show 0<N I+1 by omega) 8000000 1 4 (by decide))
  simp only [Nat.pow_one] at raised
  dsimp only [typedInputs]
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at cache indexed raised ⊢
  omega

/-- Explicit disjoint-arena namespace for a future composition. This is not
    a relocation or a proof that Loop.execute reads the frontend arena. -/
inductive ArenaName where
  | frontend
  | candidateLoop
  deriving DecidableEq,Repr

structure TaggedAddress (q : Nat) where
  arena : ArenaName
  location : Address q
  deriving DecidableEq

theorem tagged_arenas_disjoint {q : Nat} (a b : Address q) :
    (⟨.frontend,a⟩ : TaggedAddress q)≠⟨.candidateLoop,b⟩ := by
  intro eq
  have h:=congrArg TaggedAddress.arena eq
  cases h

/-- This root asserts only what the executable observeInput proves. Full
    critical-cache construction and vertex traversal in the arena remain open. -/
theorem stored_input_root (I : Instance) (b : Nat) (fit : InputFits I b) :
    PricesRep (observeInput I b fit).heap (global_large I b) (observeInput I b fit).value.1
      (observedPrices I.bars) ∧
    (observeInput I b fit).value.2=I.globalHigh ∧
    (observeInput I b fit).heap.next=1+4*N I ∧
    (observeInput I b fit).heap.allocatedWords=20*N I ∧
    (observeInput I b fit).bitOperations≤3600000000*(N I+1)*(combinedWidth I b)^2 :=
  ⟨observed_input_rep I b fit,observed_input_high I b fit,observed_input_next I b fit,
    observed_input_words I b fit,observed_input_bit_bound I b fit⟩

theorem observed_input_capacity (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).heap.next<2^(globalWidth I b) := by
  rw [observed_input_next]
  exact input_arena_room I b

theorem observed_input_encoded_words (I : Instance) (b : Nat) (fit : InputFits I b) :
    (observeInput I b fit).heap.allocatedWords*globalWidth I b≤1600*(N I+1)*combinedWidth I b := by
  rw [observed_input_words]
  have w:=Nat.mul_le_mul_left (20*N I) (global_width_linear I b)
  have n:=Nat.mul_le_mul_right (combinedWidth I b) (show 1600*N I≤1600*(N I+1) by omega)
  calc
    _≤(20*N I)*(80*combinedWidth I b) := w
    _=1600*N I*combinedWidth I b := by
      calc
        _=(20*80)*N I*combinedWidth I b := by ac_rfl
        _=_ := rfl
    _≤_ := n

theorem observed_preserves_null (I : Instance) (b : Nat) (fit : InputFits I b)
    (o : Word (globalWidth I b)) :
    (observeInput I b fit).heap.memory (zeroWord _) o=zeroWord _ := by
  rw [observe_heap]
  have ext:=input_stage_extension (emptyHeap (globalWidth I b)) (global_large I b) I.bars
    (input_price_fits I b fit) (input_arena_room I b)
  exact ext.frame (zeroWord _) (by change 0<1; omega) o

/-- Test/inspection decoder only. The frontend's maximum computation uses
    scanMaximum and never calls this list materialisation. -/
def inspectPrices {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → BitWork (List Int)
  | 0,_ => ⟨[],4*fee q⟩
  | n+1,ptr =>
    let head:=getPrice H large ptr
    let tail:=inspectPrices H large n head.value.2
    ⟨head.value.1::tail.value,head.bitOperations+tail.bitOperations+6*fee q⟩

theorem inspect_prices_exact {q : Nat} (H : Heap q) (large : 12<2^q) (zs : List Int)
    (ptr : Word q) (rep : PricesRep H large ptr zs) :
    (inspectPrices H large zs.length ptr).value=zs := by
  induction zs generalizing ptr with
  | nil => rfl
  | cons z zs ih =>
    have h:=price_list_head H large ptr z zs rep
    dsimp only [inspectPrices,List.length_cons]
    rw [h.1,ih _ h.2]

theorem inspect_prices_cost {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (ptr : Word q) :
    (inspectPrices H large n ptr).bitOperations=(15*n+4)*fee q := by
  induction n generalizing ptr with
  | zero => simp only [inspectPrices,Nat.mul_zero,Nat.zero_add]
  | succ n ih =>
    dsimp only [inspectPrices]
    rw [get_price_cost,ih]
    simp only [Nat.mul_add,Nat.add_mul]; omega

end Frontend
end Ohlc
