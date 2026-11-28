import PowerStore.Resource
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore

def readQuota {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Word q):=
 let refs:=getCache H large ptr
 let k:=readWord H refs.value.parameters (parameterOffset large 4)
 ⟨k.value,refs.bitOperations+k.bitOperations+8*fee q⟩

theorem quota_read_value {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q) (ptr : Word q)
 (C : Cache I) (rep : CacheRep I H large ptr C) : (readQuota H large ptr).value.val=I.params.K := by
 obtain ⟨refs,node,params,rest⟩:=rep
 obtain ⟨packet,pnode,dec⟩:=params
 have k:=pnode.fields 4
 have eq:=congrArg ParameterData.K dec
 dsimp only [decodeParameters] at eq
 dsimp only [readQuota]
 rw [get_cache_value H large ptr refs node]
 change (H.memory refs.parameters (parameterOffset large 4)).val=I.params.K
 rw [k]
 exact eq

theorem quota_read_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
 (readQuota H large ptr).bitOperations=21*fee q := by
 dsimp only [readQuota,readWord];rw [get_cache_cost];omega

def readBudget {q : Nat} (H : Heap q) (large : 12<2^q) (f : Fields q) : BitWork (Word q):=
 let k:=readQuota H large f.cache
 let answer : Word q:=if f.component.val=0 then ⟨k.value.val-1,by have h:=k.value.isLt;omega⟩ else k.value
 ⟨answer,k.bitOperations+8*fee q⟩

theorem budget_read_value {q : Nat} (I : Instance) (H : Heap q) (large : 12<2^q) (f : Fields q)
 (c : Component) (cache : CacheRep I H large f.cache (buildCache I).value)
 (comp : f.component=componentWord large c) : (readBudget H large f).value.val=budget I.params c := by
 have k:=quota_read_value I H large f.cache _ cache
 dsimp only [readBudget]
 rw [comp]
 cases c <;> simp [componentWord,componentNumber,budget,k]

theorem budget_read_cost {q : Nat} (H : Heap q) (large : 12<2^q) (f : Fields q) :
 (readBudget H large f).bitOperations=29*fee q := by
 dsimp only [readBudget];rw [quota_read_cost];omega

structure LoadedFacts (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (c : Component) (neg : Bool)
 (f : Fields (globalWidth I b)) : Prop where
 cache : CacheRep I H (global_large I b) f.cache (buildCache I).value
 comp : f.component=componentWord (global_large I b) c
 sign : f.negative=flagWord (global_large I b) neg
 start_lt : f.start.val<f.count.val
 finish_lt : f.finish.val<f.count.val
 start_eq : f.start.val=(preparedView I c neg).start.val
 finish_eq : f.finish.val=(preparedView I c neg).finish.val

theorem loaded_facts (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
 (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
 LoadedFacts I b H c neg (loadPrepared H ref (record_space I b)).value := by
 obtain ⟨f,node,vs,count,mat,ranks,start,finish,index,cache,comp,pad,sign⟩:=prepared_canonical I b H ref c neg ready
 rw [load_prepared_exact H ref (record_space I b) f node]
 refine ⟨cache,comp,sign,?_,?_,start,finish⟩
 · rw [start,count];exact (preparedView I c neg).start.isLt
 · rw [finish,count];exact (preparedView I c neg).finish.isLt

theorem loaded_budget_value (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
 (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
 (readBudget H (global_large I b) (loadPrepared H ref (record_space I b)).value).value.val=budget I.params c := by
 have f:=loaded_facts I b H ref c neg ready
 exact budget_read_value I H (global_large I b) _ c f.cache f.comp
end Ohlc.PowerStore
