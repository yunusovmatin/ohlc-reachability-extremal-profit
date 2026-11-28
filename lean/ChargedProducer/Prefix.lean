import ChargedProducer.Cache
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.ChargedProducer
attribute [local irreducible] Storage.globalWidth
attribute [local semireducible] Ohlc.CandidateArena.producePrefix
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

def assemblePrefixAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat)
    (width : w=globalWidth I b) (c : Component) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b))
    (n : Nat) (bound : n+1≤a.total) (tail : Word (globalWidth I b))
    (read : BitWork Code) (re : read=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c n)
    (node : Emission H (global_large I b) read.value tail)
    (rest : PrefixStage I b c node.result.heap ctx a n node.result.value) : PrefixStage I b c H ctx a (n+1) tail :=
  ⟨⟨rest.result.value,rest.result.heap,read.bitOperations+node.result.bitOperations+rest.result.bitOperations+30*fee w⟩,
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
      simp only [width,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at rc nc rr ⊢; omega⟩

theorem assemble_prefix_at_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b) (c : Component) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b))
    (n : Nat) (bound : n+1≤a.total) (tail : Word (globalWidth I b))
    (read : BitWork Code) (re : read=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c n)
    (node : Emission H (global_large I b) read.value tail)
    (rest : PrefixStage I b c node.result.heap ctx a n node.result.value) :
    assemblePrefixAt I b fit w width c H ctx rep a ae small n bound tail read re node rest=
      assemblePrefix I b fit c H ctx rep a ae small n bound tail read re node rest := by
  subst w
  unfold assemblePrefixAt assemblePrefix
  rfl

def ordinalAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (a : Layout) (c : Component) (i : Nat) : BitWork Code :=
  let M := cast (congrArg Heap width.symm) H
  let ref := cast (congrArg Word width.symm) ctx.refs.critical
  @storedOrdinal w M (width.symm ▸ global_large I b) ref ctx.refs.criticalCount.val a c i

theorem ordinal_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (a : Layout) (c : Component) (i : Nat) :
    ordinalAt I b w width H ctx a c i=storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c i := by
  subst w
  rfl

def emitAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (code : Code) (fit : CodeFits (globalWidth I b) code) (tail : Word (globalWidth I b))
    (room : H.next+1<2^(globalWidth I b)) : Emission H (global_large I b) code tail := by
  let M := cast (congrArg Heap width.symm) H
  let p := cast (congrArg Word width.symm) tail
  let v := @emitCode w M (width.symm ▸ global_large I b) code (width.symm ▸ fit) p
    (by subst w;exact room)
  have eq : Emission M (width.symm ▸ global_large I b) code p =
      Emission H (global_large I b) code tail := by subst w; rfl
  exact cast eq v

theorem emit_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (code : Code) (fit : CodeFits (globalWidth I b) code) (tail : Word (globalWidth I b))
    (room : H.next+1<2^(globalWidth I b)) :
    emitAt I b w width H code fit tail room=emitCode H (global_large I b) code fit tail room := by
  subst w
  rfl

def prefixAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (c : Component) (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b)) :
    (n : Nat) → (H : Heap (globalWidth I b)) → (ctx : Context (globalWidth I b)) → ContextRep I H (global_large I b) ctx →
    n≤a.total → (tail : Word (globalWidth I b)) → H.next+n<2^(globalWidth I b) → PrefixStage I b c H ctx a n tail
  | 0,H,ctx,_,_,tail,_ => ⟨⟨tail,H,4*fee w⟩,by intro xs rep; simpa using rep,extension_refl H,
      by simp,by simp,by simp [width]⟩
  | n+1,H,ctx,rep,bound,tail,room =>
    let read := ordinalAt I b w width H ctx a c n
    let re := ordinal_at_exact I b w width H ctx a c n
    let node := emitAt I b w width H read.value
      (by change (CodeFits (globalWidth I b) (ordinalAt I b w width H ctx a c n).value)
          rw [re]; exact read_ordinal_fits I b fit H ctx rep a c ae n (by omega)) tail (by omega)
    let nextRep := context_rep_extension I node.extended (global_large I b) ctx rep
    let rest := prefixAt I b fit w width c a ae small n node.result.heap ctx nextRep (by omega) node.result.value
      (by rw [node.next_eq]; omega)
    assemblePrefixAt I b fit w width c H ctx rep a ae small n bound tail read re node rest

theorem prefix_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (c : Component) (a : Layout) (ae : a=layout (N I) I.critical.length c) (small : a.total<2^(globalWidth I b))
    (n : Nat) (H : Heap (globalWidth I b)) (ctx : Context (globalWidth I b))
    (rep : ContextRep I H (global_large I b) ctx) (bound : n≤a.total)
    (tail : Word (globalWidth I b)) (room : H.next+n<2^(globalWidth I b)) :
    prefixAt I b fit w width c a ae small n H ctx rep bound tail room=
      producePrefix I b fit c a ae small n H ctx rep bound tail room := by
  subst w
  induction n generalizing H tail with
  | zero => rfl
  | succ n ih =>
    let read := storedOrdinal H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val a c n
    let node := emitCode H (global_large I b) read.value (read_ordinal_fits I b fit H ctx rep a c ae n (by omega))
      tail (by omega)
    let nextRep := context_rep_extension I node.extended (global_large I b) ctx rep
    have room' : node.result.heap.next+n<2^(globalWidth I b) := by
      rw [node.next_eq]
      omega
    calc
      _ = assemblePrefix I b fit c H ctx rep a ae small n bound tail read rfl node
          (prefixAt I b fit (globalWidth I b) rfl c a ae small n node.result.heap ctx nextRep (by omega) node.result.value room') := by
        rw [prefixAt]
        rw [assemble_prefix_at_exact]
        rfl
      _ = assemblePrefix I b fit c H ctx rep a ae small n bound tail read rfl node
          (producePrefix I b fit c a ae small n node.result.heap ctx nextRep (by omega) node.result.value room') := by
        rw [ih]
      _ = _ := rfl

end Ohlc.ChargedProducer


