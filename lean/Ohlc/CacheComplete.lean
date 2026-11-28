import Ohlc.CacheRaw

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

theorem raw_count_length (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit)
    (raw : RawStage I b fit start) :
    (rawCritical (observedPrices I.bars) I.params.E I.params.d).length=raw.result.value.rawCount := by
  rw [raw.count_eq,raw_length,observed_prices_length]
  change 3+6*(4*N I)=24*N I+3
  omega

theorem raw_price_cursor (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit)
    (raw : RawStage I b fit start) :
    PriceCursor raw.result.heap (global_large I b) raw.result.value.raw raw.result.value.rawCount :=
  ⟨_,raw_count_length I b fit start raw,raw.raw_rep,fun x hx=>raw_word_fits I b fit x hx⟩

def clippedRefs (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit)
    (raw : RawStage I b fit start)
    (clip : ClipStage raw.result.heap (global_large I b) raw.result.value.raw raw.result.value.rawCount
      raw.result.value.data.E raw.result.value.data.G) : CacheRefs (globalWidth I b) :=
  ⟨raw.result.value.prices,raw.result.value.parameters,clip.result.value.1,
    ⟨clip.result.value.2,by
      have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
      have cap:=cache_linear_capacity I b
      omega⟩⟩

structure CompleteStage (I : Instance) (b : Nat) (fit : InputFits I b) where
  result : Action (globalWidth I b) (Word (globalWidth I b))
  represented : CacheRep I result.heap (global_large I b) result.value (buildCache I).value
  input_pointer : (getCache result.heap (global_large I b) result.value).value.prices=(observeInput I b fit).value.1
  extended : Extension (observeInput I b fit).heap result.heap
  next_le : result.heap.next≤52*N I+9
  words_le : result.heap.allocatedWords≤260*N I+46
  charge : result.bitOperations≤(2700*N I+600)*fee (globalWidth I b)

def assembleComplete (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit)
    (raw : RawStage I b fit start)
    (clip : ClipStage raw.result.heap (global_large I b) raw.result.value.raw raw.result.value.rawCount
      raw.result.value.data.E raw.result.value.data.G)
    (header : CacheHeaderStage clip.result.heap (global_large I b) (clippedRefs I b fit start raw clip)) :
    CompleteStage I b fit :=
  ⟨⟨header.result.value,header.result.heap,raw.result.bitOperations+clip.result.bitOperations+header.result.bitOperations+24*fee (globalWidth I b)⟩,
    by
      have ext : Extension raw.result.heap header.result.heap :=
        @extension_trans (globalWidth I b) raw.result.heap clip.result.heap header.result.heap clip.extended header.extended
      have represented:=clip.represented _ raw.raw_rep (raw_count_length I b fit start raw)
      have list_eq : (rawCritical (observedPrices I.bars) I.params.E I.params.d).filter
          (fun x=>decide (raw.result.value.data.E≤x ∧ x≤raw.result.value.data.G))=I.critical := by
        rw [raw.data_eq]; rfl
      rw [list_eq] at represented
      refine ⟨clippedRefs I b fit start raw clip,header.represented,?_,?_,?_,?_⟩
      · change ParametersRep header.result.heap (global_large I b) raw.result.value.parameters
          ⟨I.params.E,I.params.d,I.params.K,(buildCache I).value.size,I.globalHigh⟩
        rw [(buildCache I).value.size_eq]
        exact parameters_rep_extension ext (global_large I b) _ _ raw.params_rep
      · change PricesRep header.result.heap (global_large I b) raw.result.value.prices
          (observedPrices (buildCache I).value.bars)
        rw [(buildCache I).value.bars_eq]
        exact prices_rep_extension ext (global_large I b) _ _ raw.prices_rep
      · change PricesRep header.result.heap (global_large I b) clip.result.value.1 (buildCache I).value.critical
        rw [(buildCache I).value.critical_eq]
        exact prices_rep_extension header.extended (global_large I b) _ _ represented.1
      · change clip.result.value.2=(buildCache I).value.critical.length
        rw [(buildCache I).value.critical_eq]
        exact represented.2,
    by
      rw [get_cache_value _ _ _ _ header.represented]
      exact raw.prices_eq.trans start.prices_eq,
    by
      exact @extension_trans (globalWidth I b) (observeInput I b fit).heap start.result.heap header.result.heap
        start.extended (@extension_trans (globalWidth I b) start.result.heap raw.result.heap header.result.heap
          raw.extended (@extension_trans (globalWidth I b) raw.result.heap clip.result.heap header.result.heap clip.extended header.extended)),
    by
      have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
      rw [header.next_eq,clip.next_eq,raw.next_eq]
      omega,
    by
      have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
      rw [header.words_eq,clip.words_eq,raw.words_eq]
      omega,
    by
      have r:=raw.charge; have c:=clip.charge; have h:=header.charge
      have eq : (60*raw.result.value.rawCount+4)*fee (globalWidth I b)=
        (1440*N I+184)*fee (globalWidth I b) := by rw [raw.count_eq]; congr 1; omega
      rw [eq] at c
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleComplete

def completeStage (I : Instance) (b : Nat) (fit : InputFits I b) : CompleteStage I b fit :=
  let start:=startStage I b fit
  let raw:=rawStage I b fit start
  let efit : Fits (globalWidth I b) (.finite raw.result.value.data.E) := by
    rw [raw.data_eq]; exact (original_parameters_fit I b fit).1
  let gfit : Fits (globalWidth I b) (.finite raw.result.value.data.G) := by
    rw [raw.data_eq]; exact (original_parameters_fit I b fit).2.2.2.2
  let clip:=clippingStage raw.result.heap (global_large I b) raw.result.value.data.E raw.result.value.data.G efit gfit
    raw.result.value.rawCount raw.result.value.raw (raw_price_cursor I b fit start raw) (by
      have cap:=cache_linear_capacity I b
      rw [raw.next_eq,raw.count_eq]; omega)
  let header:=cacheHeaderStage clip.result.heap (global_large I b) (clippedRefs I b fit start raw clip) (by
    have cap:=cache_linear_capacity I b
    have cnt:=Nat.le_trans clip.count_le (Nat.le_of_eq raw.count_eq)
    rw [clip.next_eq,raw.next_eq]; omega)
  assembleComplete I b fit start raw clip header

attribute [irreducible] completeStage

end CacheArena
end Ohlc
