import Ohlc.CandidatePrefix
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

/-- Hoare invariant at every actual descending-ordinal call: the already
    emitted suffix is stored in source order; remaining prefix is logical only. -/
structure GenerationInvariant (I : Instance) (b : Nat) (c : Component)
    (origin H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b))
    (a : Layout) (remaining : Nat) (output : Word (globalWidth I b)) : Prop where
  layout_eq : a=layout (N I) I.critical.length c
  count_bound : remaining≤a.total
  represented : CodesRep H (global_large I b) output ((reference I c).drop remaining)
  context : ContextRep I H (global_large I b) ctx
  extended : Extension origin H
  next_eq : H.next=origin.next+(a.total-remaining)
  words_eq : H.allocatedWords=origin.allocatedWords+11*(a.total-remaining)
  capacity : H.next+remaining<2^(globalWidth I b)

theorem initial_generation_invariant (I : Instance) (b : Nat) (c : Component)
    (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b))
    (rep : ContextRep I H (global_large I b) ctx) (a : Layout)
    (ae : a=layout (N I) I.critical.length c) (room : H.next+a.total<2^(globalWidth I b)) :
    GenerationInvariant I b c H H ctx a a.total (zeroWord _) := by
  have len : (reference I c).length=a.total := by rw [reference_length,ae]; rfl
  exact ⟨ae,Nat.le_refl _,by rw [←len,List.drop_length]; exact .nil,rep,extension_refl _,by simp,by simp,room⟩

theorem generation_consecution (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (origin H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (a : Layout)
    (r : Nat) (ptr : Word (globalWidth I b)) (inv : GenerationInvariant I b c origin H ctx a (r+1) ptr) :
    let read:=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c r
    let node:=emitCode H (global_large I b) read.value
      (read_ordinal_fits I b fit H ctx inv.context a c inv.layout_eq r (by have h:=inv.count_bound; omega)) ptr (by have h:=inv.capacity; omega)
    GenerationInvariant I b c origin node.result.heap ctx a r node.result.value ∧
    CodeFits (globalWidth I b) read.value ∧ r<r+1 ∧
    read.bitOperations+node.result.bitOperations+30*fee (globalWidth I b)≤400*(I.critical.length+1)*fee (globalWidth I b) := by
  let read:=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c r
  let node:=emitCode H (global_large I b) read.value
    (read_ordinal_fits I b fit H ctx inv.context a c inv.layout_eq r (by have h:=inv.count_bound; omega)) ptr (by have h:=inv.capacity; omega)
  have bound:=inv.count_bound
  have cap:=inv.capacity
  have len : (reference I c).length=a.total := by rw [reference_length,inv.layout_eq]; rfl
  have get:=read_ordinal_get I b H ctx inv.context a c inv.layout_eq r (by omega)
  have code : (reference I c)[r]'(by omega)=read.value := (List.getElem?_eq_some_iff.mp get).choose_spec
  have stored:=node.represented _ inv.represented
  have represent : CodesRep node.result.heap (global_large I b) node.result.value ((reference I c).drop r) := by
    rw [List.drop_eq_getElem_cons (by omega : r<(reference I c).length),code]
    exact stored
  have next : node.result.heap.next=origin.next+(a.total-r) := by rw [node.next_eq,inv.next_eq]; omega
  have words : node.result.heap.allocatedWords=origin.allocatedWords+11*(a.total-r) := by rw [node.words_eq,inv.words_eq]; omega
  have invar : GenerationInvariant I b c origin node.result.heap ctx a r node.result.value :=
    ⟨inv.layout_eq,by omega,represent,context_rep_extension I node.extended (global_large I b) ctx inv.context,
      @extension_trans (globalWidth I b) origin H node.result.heap inv.extended node.extended,next,words,
      by rw [node.next_eq]; omega⟩
  have small : a.total<2^(globalWidth I b) := by have eq:=inv.next_eq; omega
  have rawRead:=stored_ordinal_cost H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a
    (stored_layout_small I b c a inv.layout_eq small) c r (by omega)
  have nc:=node.charge
  have rc : read.bitOperations≤(30*I.critical.length+134)*fee (globalWidth I b) :=
    Nat.le_trans rawRead (Nat.le_of_eq (by rw [inv.context.2.2.2]))
  change GenerationInvariant I b c origin node.result.heap ctx a r node.result.value ∧ _
  refine ⟨invar,read_ordinal_fits I b fit H ctx inv.context a c inv.layout_eq r (by omega),by omega,?_⟩
  change read.bitOperations+node.result.bitOperations+30*fee (globalWidth I b)≤_
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at rc nc ⊢; omega

theorem generation_completion (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (origin H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b)) (a : Layout)
    (r : Nat) (ptr : Word (globalWidth I b)) (inv : GenerationInvariant I b c origin H ctx a r ptr) :
    let run:=producePrefix I b fit c a inv.layout_eq (by have h:=inv.next_eq; have k:=inv.count_bound; have s:=inv.capacity; omega)
      r H ctx inv.context inv.count_bound ptr inv.capacity
    CodesRep run.result.heap (global_large I b) run.result.value (reference I c) ∧
    Extension origin run.result.heap ∧ run.result.heap.next=origin.next+a.total ∧
    run.result.heap.allocatedWords=origin.allocatedWords+11*a.total := by
  let run:=producePrefix I b fit c a inv.layout_eq (by have h:=inv.next_eq; have k:=inv.count_bound; have s:=inv.capacity; omega)
    r H ctx inv.context inv.count_bound ptr inv.capacity
  have rep:=run.represented _ inv.represented
  rw [List.take_append_drop] at rep
  change CodesRep run.result.heap (global_large I b) run.result.value (reference I c) ∧ _
  exact ⟨rep,@extension_trans (globalWidth I b) origin H run.result.heap inv.extended run.extended,
    by rw [run.next_eq,inv.next_eq]; have k:=inv.count_bound; omega,
    by rw [run.words_eq,inv.words_eq]; have k:=inv.count_bound; omega⟩

end CandidateArena
end Ohlc
