import Ohlc.CacheRepresentation

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

def originalParameters (I : Instance) : ParameterData := ⟨I.params.E,I.params.d,I.params.K,N I,I.globalHigh⟩

theorem cache_linear_capacity (I : Instance) (b : Nat) : 1000*(N I+1)<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have p:=Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤3 by decide)
  simp only [Nat.pow_one] at p
  omega

theorem original_parameters_fit (I : Instance) (b : Nat) (fit : InputFits I b) :
    ParameterFits (globalWidth I b) (originalParameters I) := by
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (show b≤globalWidth I b by have h:=global_width_covers_price I b; omega)
  have quota : natWidth I.params.K≤globalWidth I b := by rw [quota_width]; dsimp only [globalWidth,combinedWidth]; omega
  have cap:=cache_linear_capacity I b
  exact ⟨Nat.lt_of_lt_of_le (input_entry_magnitude I b fit) pow,
    Nat.lt_of_lt_of_le (input_distance_magnitude I b fit) pow,
    nat_magnitude_of_width _ _ quota,by change N I<2^(globalWidth I b); omega,
    Nat.lt_of_lt_of_le (input_observed_magnitude I b fit I.globalHigh (global_high_observed I)) pow⟩

structure StartRefs (q : Nat) where
  prices : Word q
  parameters : Word q
  data : ParameterData

structure StartStage (I : Instance) (b : Nat) (fit : InputFits I b) where
  result : Action (globalWidth I b) (StartRefs (globalWidth I b))
  data_eq : result.value.data=originalParameters I
  prices_eq : result.value.prices=(observeInput I b fit).value.1
  prices_rep : PricesRep result.heap (global_large I b) result.value.prices (observedPrices I.bars)
  params_rep : ParametersRep result.heap (global_large I b) result.value.parameters (originalParameters I)
  next_eq : result.heap.next=4*N I+2
  words_eq : result.heap.allocatedWords=20*N I+10
  extended : Extension (observeInput I b fit).heap result.heap
  charge : result.bitOperations≤(226*N I+180)*fee (globalWidth I b)

/-- Small assembly lemma keeps the concrete dependent allocator contracts
    opaque; all data arguments are supplied by the executable startStage. -/
def assembleStart (I : Instance) (b : Nat) (fit : InputFits I b)
    (input : Action (globalWidth I b) (Word (globalWidth I b) × Int))
    (input_eq : input=observeInput I b fit)
    (pdata : ParameterData) (pdata_eq : pdata=originalParameters I)
    (params : ParameterStage input.heap (global_large I b) pdata)
    (count : BitWork Nat) (count_eq : count=countInput (globalWidth I b) I.bars)
    (read : BitWork ParameterData) (read_eq : read=getParameters params.result.heap (global_large I b) params.result.value) :
    StartStage I b fit :=
  ⟨⟨⟨input.value.1,params.result.value,read.value⟩,params.result.heap,
      input.bitOperations+count.bitOperations+params.result.bitOperations+read.bitOperations+24*fee (globalWidth I b)⟩,
    by change read.value=originalParameters I; rw [read_eq,get_parameters_value _ _ _ _ params.represented,pdata_eq],
    by exact congrArg Prod.fst (congrArg Action.value input_eq),
    by
      have rep : PricesRep input.heap (global_large I b) input.value.1 (observedPrices I.bars) := by
        rw [input_eq]; exact observed_input_rep I b fit
      exact prices_rep_extension params.extended (global_large I b) input.value.1 _ rep,
    by change ParametersRep params.result.heap (global_large I b) params.result.value (originalParameters I)
       rw [←pdata_eq]; exact params.represented,
    by
      have ni : input.heap.next=1+4*N I := by rw [input_eq,observed_input_next]
      rw [params.next_eq,ni]; omega,
    by
      have wi : input.heap.allocatedWords=20*N I := by rw [input_eq,observed_input_words]
      rw [params.words_eq,wi],
    by rw [←input_eq]; exact params.extended,
    by
      have obs : input.bitOperations≤(223*N I+22)*fee (globalWidth I b) := by
        rw [input_eq]; exact observed_input_cost_raw I b fit
      have ps:=params.charge
      have cc : count.bitOperations=(3*N I+2)*fee (globalWidth I b) := by rw [count_eq,count_input_cost]; rfl
      have rr : read.bitOperations=24*fee (globalWidth I b) := by rw [read_eq,get_parameters_cost]
      rw [cc,rr]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleStart

def startStage (I : Instance) (b : Nat) (fit : InputFits I b) : StartStage I b fit :=
  let input:=observeInput I b fit
  let count:=countInput (globalWidth I b) I.bars
  let pdata : ParameterData:=⟨I.params.E,I.params.d,I.params.K,count.value,input.value.2⟩
  have agrees : pdata=originalParameters I := by
    dsimp only [pdata,count,input]; rw [count_input_value,observed_input_high]; rfl
  let params:=parameterStage input.heap (global_large I b) pdata (by rw [agrees]; exact original_parameters_fit I b fit) (by
    have cap:=cache_linear_capacity I b
    dsimp only [input]; rw [observed_input_next]; omega)
  let read:=getParameters params.result.heap (global_large I b) params.result.value
  assembleStart I b fit input rfl pdata agrees params count rfl read rfl

attribute [irreducible] startStage

end CacheArena
end Ohlc
