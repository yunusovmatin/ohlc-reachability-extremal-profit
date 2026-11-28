import Ohlc.CacheStart

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

structure RawRefs (q : Nat) where
  prices : Word q
  parameters : Word q
  raw : Word q
  rawCount : Nat
  data : ParameterData

structure RawStage (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit) where
  result : Action (globalWidth I b) (RawRefs (globalWidth I b))
  data_eq : result.value.data=originalParameters I
  prices_eq : result.value.prices=start.result.value.prices
  prices_rep : PricesRep result.heap (global_large I b) result.value.prices (observedPrices I.bars)
  params_rep : ParametersRep result.heap (global_large I b) result.value.parameters (originalParameters I)
  raw_rep : PricesRep result.heap (global_large I b) result.value.raw
    (rawCritical (observedPrices I.bars) I.params.E I.params.d)
  count_eq : result.value.rawCount=24*N I+3
  next_eq : result.heap.next=28*N I+5
  words_eq : result.heap.allocatedWords=140*N I+25
  extended : Extension start.result.heap result.heap
  charge : result.bitOperations≤(1226*N I+330)*fee (globalWidth I b)

theorem start_profile_cursor (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit) :
    ProfileCursor start.result.heap (global_large I b) start.result.value.prices
      (4*start.result.value.data.count) start.result.value.data.d := by
  refine ⟨observedPrices I.bars,?_,start.prices_rep,?_⟩
  · rw [observed_prices_length,start.data_eq]; rfl
  · rw [start.data_eq]; exact input_profiles_fit I b fit

def assembleRaw (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit)
    (profiles : ProfilesStage start.result.heap (global_large I b) start.result.value.prices
      (4*start.result.value.data.count) start.result.value.data.d)
    (entry : PrefixStage profiles.result.heap (global_large I b)
      [start.result.value.data.E,start.result.value.data.E+start.result.value.data.d-1,
        start.result.value.data.E+start.result.value.data.d] profiles.result.value 120) : RawStage I b fit start :=
  ⟨⟨⟨start.result.value.prices,start.result.value.parameters,entry.result.value,
      6*(4*start.result.value.data.count)+3,start.result.value.data⟩,
      entry.result.heap,start.result.bitOperations+profiles.result.bitOperations+entry.result.bitOperations+20*fee (globalWidth I b)⟩,
    start.data_eq,rfl,
    by
      exact prices_rep_extension (@extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap profiles.extended entry.extended)
        (global_large I b) start.result.value.prices (observedPrices I.bars) start.prices_rep,
    by
      exact parameters_rep_extension (@extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap profiles.extended entry.extended)
        (global_large I b) start.result.value.parameters (originalParameters I) start.params_rep,
    by
      have plen : (observedPrices I.bars).length=4*start.result.value.data.count := by
        rw [observed_prices_length,start.data_eq]; rfl
      have pr:=profiles.represented _ start.prices_rep plen
      have er:=entry.represented _ pr
      simpa only [start.data_eq,originalParameters,rawCritical,profileValues,List.cons_append,List.nil_append] using er,
    by change 6*(4*start.result.value.data.count)+3=24*N I+3; rw [start.data_eq]; dsimp only [originalParameters]; omega,
    by rw [entry.next_eq,profiles.next_eq,start.next_eq,start.data_eq]
       simp only [originalParameters,List.length_cons,List.length_nil]; omega,
    by rw [entry.words_eq,profiles.words_eq,start.words_eq,start.data_eq]
       simp only [originalParameters,List.length_cons,List.length_nil]; omega,
    by
      exact @extension_trans (globalWidth I b) start.result.heap profiles.result.heap entry.result.heap
        profiles.extended entry.extended,
    by
      have s:=start.charge; have p:=profiles.charge; have e:=entry.charge
      have ce : start.result.value.data.count=N I := congrArg ParameterData.count start.data_eq
      have pe : (250*(4*start.result.value.data.count)+4)*fee (globalWidth I b)=
          (1000*N I+4)*fee (globalWidth I b) := by rw [ce]; congr 1; omega
      rw [pe] at p
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleRaw

def rawStage (I : Instance) (b : Nat) (fit : InputFits I b) (start : StartStage I b fit) : RawStage I b fit start :=
  let dfit : Fits (globalWidth I b) (.finite start.result.value.data.d) := by
    rw [start.data_eq]; exact (original_parameters_fit I b fit).2.1
  let profiles:=profilesStage start.result.heap (global_large I b) start.result.value.data.d dfit
    (4*start.result.value.data.count) start.result.value.prices (start_profile_cursor I b fit start) (by
      have cap:=cache_linear_capacity I b
      rw [start.next_eq,start.data_eq]; dsimp only [originalParameters]; omega)
  let entry:=entryBlock profiles.result.heap (global_large I b) start.result.value.data.E start.result.value.data.d
    (by rw [start.data_eq]; exact input_entry_fit I b fit) dfit profiles.result.value (by
      have cap:=cache_linear_capacity I b
      rw [profiles.next_eq,start.next_eq,start.data_eq]; dsimp only [originalParameters]; omega)
  assembleRaw I b fit start profiles entry

attribute [irreducible] rawStage

end CacheArena
end Ohlc
