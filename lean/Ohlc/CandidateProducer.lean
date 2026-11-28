import Ohlc.CandidateInvariant
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

structure ProducedFrom (I : Instance) (b : Nat) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) where
  result : Action (globalWidth I b) (Word (globalWidth I b) × Word (globalWidth I b))
  codes : CodesRep result.heap (global_large I b) result.value.1 (reference I c)
  count_eq : result.value.2.val=(reference I c).length
  cache_rep : CacheRep I result.heap (global_large I b) cache C
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+(reference I c).length
  words_eq : result.heap.allocatedWords=H.allocatedWords+11*(reference I c).length
  charge : result.bitOperations≤300000000000000*(N I+1)^4*(combinedWidth I b)^2

def assembleProduced (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) (cacheRep : CacheRep I H (global_large I b) cache C)
    (read : BitWork (Context (globalWidth I b))) (readEq : read=readContext H (global_large I b) cache)
    (ctxRep : ContextRep I H (global_large I b) read.value)
    (shape : BitWork Layout) (shapeEq : shape=layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c)
    (ae : shape.value=layout (N I) I.critical.length c) (small : shape.value.total<2^(globalWidth I b))
    (run : PrefixStage I b c H read.value shape.value shape.value.total (zeroWord _)) : ProducedFrom I b c C H cache := by
  have len : shape.value.total=(reference I c).length := by rw [reference_length,ae]; rfl
  have pr:=run.represented [] .nil
  have codeRep : CodesRep run.result.heap (global_large I b) run.result.value (reference I c) := by
    have eq : (reference I c).take shape.value.total++[]=reference I c := by
      rw [len,List.take_length,List.append_nil]
    exact Eq.mp (congrArg (fun xs=>CodesRep run.result.heap (global_large I b) run.result.value xs) eq) pr
  refine ⟨⟨(run.result.value,⟨shape.value.total,small⟩),run.result.heap,
    read.bitOperations+shape.bitOperations+run.result.bitOperations+48*fee (globalWidth I b)⟩,
    codeRep,len,cache_rep_extension I run.extended (global_large I b) cache C cacheRep,run.extended,
    run.next_eq.trans (congrArg (H.next+·) len),run.words_eq.trans (congrArg (fun n=>H.allocatedWords+11*n) len),?_⟩
  have rd : read.bitOperations=52*fee (globalWidth I b) := by rw [readEq,read_context_cost]
  have sh : shape.bitOperations≤100*fee (globalWidth I b) := by
    rw [shapeEq]
    have n : read.value.parameters.count=N I := congrArg ParameterData.count ctxRep.1
    have total : totalSize read.value.parameters.count read.value.refs.criticalCount.val c<2^(globalWidth I b) := by
      rw [n,ctxRep.2.2.2]
      simpa only [ae,layout] using small
    exact layout_bits_cost (global_large I b) _ _ c (by rw [n]; simp [N,Instance.bars]) total
  have cc : shape.value.total≤1401*(N I+1)^3 := by rw [len,reference_bits I C c]; exact actual_candidate_count I C c
  have kr : I.critical.length+1≤24*(N I+1) := by have h:=instance_critical_bound I; change I.critical.length≤24*N I+3 at h; omega
  have scaled:=Nat.mul_le_mul cc (Nat.mul_le_mul_left 400 kr)
  have norm : (1401*(N I+1)^3)*(400*(24*(N I+1)))=13449600*(N I+1)^4 := by
    have factor : 400*(24*(N I+1))=9600*(N I+1) := by
      rw [←Nat.mul_assoc]
    rw [factor]
    simpa only [Nat.pow_one,Nat.reduceAdd,Nat.reduceMul] using monomial_product 3 1 1401 9600 (N I+1)
  rw [norm] at scaled
  have gf:=Nat.mul_le_mul_right (fee (globalWidth I b)) scaled
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have of:=Nat.mul_le_mul_right (fee (globalWidth I b)) one
  have rc:=run.charge
  have total : read.bitOperations+shape.bitOperations+run.result.bitOperations+48*fee (globalWidth I b)≤13500000*(N I+1)^4*fee (globalWidth I b) := by
    rw [rd]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at sh gf of rc ⊢; omega
  have fees:=Nat.mul_le_mul_left (13500000*(N I+1)^4) (global_fee_linear I b)
  have eq : (13500000*(N I+1)^4)*(16000000*(combinedWidth I b)^2)=216000000000000*(N I+1)^4*(combinedWidth I b)^2 := by
    calc
      _=(13500000*16000000)*(N I+1)^4*(combinedWidth I b)^2 := by ac_rfl
      _=_ := rfl
  rw [eq] at fees
  simp only [Nat.mul_assoc] at total fees ⊢; omega

attribute [irreducible] assembleProduced

/-- The Cache argument is a ghost specification value. Every runtime count and
    peak comes from getCache/getParameters/getPrice through stored references. -/
def generateFromStored (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (C : Cache I)
    (H : Heap (globalWidth I b)) (cache : Word (globalWidth I b)) (cacheRep : CacheRep I H (global_large I b) cache C)
    (room : H.next+(reference I c).length<2^(globalWidth I b)) : ProducedFrom I b c C H cache :=
  let read:=readContext H (global_large I b) cache
  let ctxRep:=read_context_rep I H (global_large I b) cache C cacheRep
  let shape:=layoutBits (globalWidth I b) read.value.parameters.count read.value.refs.criticalCount.val c
  let ae : shape.value=layout (N I) I.critical.length c := by
    rw [layout_bits_value,ctxRep.2.2.2,show read.value.parameters.count=N I from congrArg ParameterData.count ctxRep.1]
  let count : shape.value.total=(reference I c).length := by rw [reference_length,ae]; rfl
  let small : shape.value.total<2^(globalWidth I b) := by rw [count]; omega
  let run:=producePrefix I b fit c shape.value ae small shape.value.total H read.value ctxRep (Nat.le_refl _) (zeroWord _)
    (by rw [count]; exact room)
  assembleProduced I b fit c C H cache cacheRep read rfl ctxRep shape rfl ae small run

attribute [irreducible] generateFromStored

end CandidateArena
end Ohlc
