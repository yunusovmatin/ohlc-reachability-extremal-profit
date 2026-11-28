import Ohlc.CandidateSource
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

structure Emission {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (tail : Word q) where
  result : Action q (Word q)
  represented : ∀xs,CodesRep H large tail xs → CodesRep result.heap large result.value (e::xs)
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+11
  charge : result.bitOperations≤100*fee q

def emitCode {q : Nat} (H : Heap q) (large : 12<2^q) (e : Code) (fit : CodeFits q e)
    (tail : Word q) (room : H.next+1<2^q) : Emission H large e tail :=
  ⟨storeCodeNode H large e fit tail room,
    by
      intro xs rep
      exact .cons _ _ _ e xs (store_node_rep H large e fit tail room)
        (decode_encode_code large e fit) (codes_rep_extension (store_node_extension H large e fit tail room) large tail xs rep),
    store_node_extension H large e fit tail room,store_node_next H large e fit tail room,
    store_node_words H large e fit tail room,store_node_cost H large e fit tail room⟩

attribute [irreducible] emitCode

structure PrefixStage (I : Instance) (b : Nat) (c : Component) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (a : Layout) (n : Nat) (tail : Word (globalWidth I b)) where
  result : Action (globalWidth I b) (Word (globalWidth I b))
  represented : ∀xs,CodesRep H (global_large I b) tail xs →
    CodesRep result.heap (global_large I b) result.value ((reference I c).take n++xs)
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+n
  words_eq : result.heap.allocatedWords=H.allocatedWords+11*n
  charge : result.bitOperations≤(n*(400*(I.critical.length+1))+4)*fee (globalWidth I b)

def assemblePrefix (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b))
    (n : Nat) (bound : n+1≤a.total) (tail : Word (globalWidth I b))
    (read : BitWork Code) (re : read=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c n)
    (node : Emission H (global_large I b) read.value tail)
    (rest : PrefixStage I b c node.result.heap ctx a n node.result.value) : PrefixStage I b c H ctx a (n+1) tail :=
  ⟨⟨rest.result.value,rest.result.heap,read.bitOperations+node.result.bitOperations+rest.result.bitOperations+30*fee (globalWidth I b)⟩,
    by
      intro xs xsrep
      have r:=rest.represented (read.value::xs) (node.represented xs xsrep)
      have get:=(read_ordinal_get I b H ctx rep a c ae n (by omega))
      rw [←re] at get
      simpa only [List.take_succ,get,Option.toList_some,List.append_assoc,List.cons_append,List.nil_append] using r,
    @extension_trans (globalWidth I b) H node.result.heap rest.result.heap node.extended rest.extended,
    by rw [rest.next_eq,node.next_eq]; omega,
    by rw [rest.words_eq,node.words_eq]; omega,
    by
      have rc:=stored_ordinal_cost H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a
        (stored_layout_small I b c a ae small) c n (by omega)
      rw [←re,rep.2.2.2] at rc
      have nc:=node.charge
      have rr:=rest.charge
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at rc nc rr ⊢; omega⟩

attribute [irreducible] assemblePrefix

/-- Actual descending ordinal loop. It creates code nodes directly; all logical
    reference lists occur only in erased specifications and proofs. -/
def producePrefix (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b)) :
    (n : Nat) → (H : Heap (globalWidth I b)) → (ctx : Context (globalWidth I b)) → ContextRep I H (global_large I b) ctx →
    n≤a.total → (tail : Word (globalWidth I b)) → H.next+n<2^(globalWidth I b) → PrefixStage I b c H ctx a n tail
  | 0,H,ctx,_,_,tail,_=>⟨⟨tail,H,4*fee (globalWidth I b)⟩,
      by intro xs rep; simpa using rep,extension_refl H,by simp,by simp,by simp⟩
  | n+1,H,ctx,rep,bound,tail,room=>
    let read:=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c n
    let node:=emitCode H (global_large I b) read.value (read_ordinal_fits I b fit H ctx rep a c ae n (by omega)) tail (by omega)
    let nextRep:=context_rep_extension I node.extended (global_large I b) ctx rep
    let rest:=producePrefix I b fit c a ae small n node.result.heap ctx nextRep (by omega) node.result.value (by rw [node.next_eq]; omega)
    assemblePrefix I b fit c H ctx rep a ae small n bound tail read rfl node rest

attribute [irreducible] producePrefix

end CandidateArena
end Ohlc
