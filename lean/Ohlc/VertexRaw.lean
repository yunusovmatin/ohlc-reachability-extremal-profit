import Ohlc.VertexPosts

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def rawCount {q : Nat} (ctx : Context q) : Nat :=
  (ctx.parameters.count+1)*(ctx.refs.criticalCount.val+1)+2*ctx.parameters.count+3

theorem context_raw_count (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) : rawCount ctx=(Weighted.vertexCandidates I).length := by
  have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
  simp only [rawCount,n,rep.2.2.2,vertex_candidates_length]

theorem context_price_cursor (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx) :
    PriceCursor H (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val :=
  ⟨I.critical,rep.2.2.2.symm,rep.2.2.1,fun h hh=>critical_word_fits I b fit h hh⟩

structure RawStage (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) where
  result : Action (globalWidth I b) (Word (globalWidth I b))
  represented : VerticesRep result.heap (global_large I b) result.value (Weighted.vertexCandidates I)
  next_eq : result.heap.next=H.next+(Weighted.vertexCandidates I).length
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*(Weighted.vertexCandidates I).length
  extended : Extension H result.heap
  charge : result.bitOperations≤3000*(N I+1)^2*fee (globalWidth I b)

def assembleRawVertices (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (terms : VStage H (global_large I b) [.terminal .live,.terminal .nonloss,.terminal .loss] (zeroWord _) 166)
    (posts : VStage terms.result.heap (global_large I b) (postSequence ctx.parameters.count) terms.result.value
      (130*ctx.parameters.count+4))
    (boundaries : BoundariesStage posts.result.heap (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val
      (ctx.parameters.count+1) posts.result.value) : RawStage I b H :=
  ⟨⟨boundaries.result.value,boundaries.result.heap,
      terms.result.bitOperations+posts.result.bitOperations+boundaries.result.bitOperations+30*fee (globalWidth I b)⟩,
    by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      have tr:=terms.represented [] .nil
      have pr:=posts.represented _ tr
      have ext : Extension H posts.result.heap :=
        @extension_trans (globalWidth I b) H terms.result.heap posts.result.heap terms.extended posts.extended
      have cr:=prices_rep_extension ext (global_large I b) _ _ rep.2.2.1
      have br:=boundaries.represented I.critical cr rep.2.2.2.symm _ pr
      simpa only [n,boundarySequence,postSequence,Weighted.vertexCandidates,Weighted.liveOptions,
        List.map_cons,List.map_map,List.append_nil,Function.comp_def] using br,
    by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      rw [boundaries.next_eq,posts.next_eq,terms.next_eq]
      simp only [List.length_cons,List.length_nil,post_sequence_length,vertex_candidates_length,n,rep.2.2.2]
      omega,
    by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      rw [boundaries.words_eq,posts.words_eq,terms.words_eq]
      simp only [List.length_cons,List.length_nil,post_sequence_length,vertex_candidates_length,n,rep.2.2.2,Nat.mul_add]
      omega,
    by
      exact @extension_trans (globalWidth I b) H terms.result.heap boundaries.result.heap terms.extended
        (@extension_trans (globalWidth I b) terms.result.heap posts.result.heap boundaries.result.heap posts.extended boundaries.extended),
    by
      have t:=terms.charge; have p:=posts.charge; have bd:=boundaries.charge
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      have pe : (130*ctx.parameters.count+4)*fee (globalWidth I b)=(130*N I+4)*fee (globalWidth I b) := by rw [n]
      have be : (100*(ctx.parameters.count+1)*(ctx.refs.criticalCount.val+1)+4)*fee (globalWidth I b)=
        (100*(N I+1)*(I.critical.length+1)+4)*fee (globalWidth I b) := by rw [n,rep.2.2.2]
      rw [pe] at p
      rw [be] at bd
      have crit:=instance_critical_bound I
      have cm : I.critical.length+1≤24*(N I+1) := by change I.critical.length≤24*N I+3 at crit; omega
      have scaled:=Nat.mul_le_mul_left (100*(N I+1)) cm
      have eq : 100*(N I+1)*(24*(N I+1))=2400*(N I+1)^2 := by
        simpa only [Nat.pow_one,Nat.reduceMul] using monomial_product 1 1 100 24 (N I+1)
      rw [eq] at scaled
      have sf:=Nat.mul_le_mul_right (fee (globalWidth I b)) scaled
      have grow : N I+1≤(N I+1)^2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
      have pos : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
      have gf:=Nat.mul_le_mul_right (fee (globalWidth I b)) grow
      have of:=Nat.mul_le_mul_right (fee (globalWidth I b)) pos
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc,Nat.one_mul] at t p bd sf gf of ⊢
      omega⟩

attribute [irreducible] assembleRawVertices

def rawFromContext (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (room : H.next+rawCount ctx<2^(globalWidth I b)) : RawStage I b H :=
  let terms:=terminalGroup H (global_large I b) (zeroWord _) (by dsimp only [rawCount] at room; omega)
  let posts:=postGroups terms.result.heap (global_large I b) ctx.parameters.count (by
    have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
    rw [n]; have cap:=global_index_capacity I b; omega) terms.result.value (by
      rw [terms.next_eq]; dsimp only [rawCount] at room; simp only [List.length_cons,List.length_nil]; omega)
  let ext:=@extension_trans (globalWidth I b) H terms.result.heap posts.result.heap terms.extended posts.extended
  let cursor:=context_price_cursor I b fit H ctx rep
  let boundaries:=boundaryGroups posts.result.heap (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val
    (price_cursor_extension ext (global_large I b) _ _ cursor) (ctx.parameters.count+1) (by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      rw [n]; have cap:=global_index_capacity I b; omega) posts.result.value (by
      rw [posts.next_eq,terms.next_eq,post_sequence_length]
      dsimp only [rawCount] at room; simp only [List.length_cons,List.length_nil]; omega)
  assembleRawVertices I b H ctx rep terms posts boundaries

attribute [irreducible] rawFromContext

end VertexArena
end Ohlc
