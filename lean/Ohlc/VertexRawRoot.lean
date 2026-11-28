import Ohlc.VertexRaw

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

theorem cache_node_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (refs : CacheRefs q) (rep : CacheNode H large ptr refs) : CacheNode J large ptr refs :=
  ⟨Nat.lt_of_lt_of_le rep.live ext.next,by rw [ext.frame ptr rep.live]; exact rep.tag,
    by rw [ext.frame ptr rep.live]; exact rep.length,fun i=>(ext.frame ptr rep.live _).trans (rep.fields i)⟩

theorem cache_rep_extension (I : Instance) {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (C : Cache I) (rep : CacheRep I H large ptr C) : CacheRep I J large ptr C := by
  obtain ⟨refs,header,params,prices,crit,count⟩:=rep
  exact ⟨refs,cache_node_extension ext large ptr refs header,parameters_rep_extension ext large _ _ params,
    prices_rep_extension ext large _ _ prices,prices_rep_extension ext large _ _ crit,count⟩

theorem vertex_arena_capacity (I : Instance) (b : Nat) : 100*(N I+1)^2<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have grow:=Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 2≤3 by decide)
  have pos : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

structure RawResult (q : Nat) where
  cache : Word q
  vertices : Word q
  count : Nat
  context : Context q

structure RawRun (I : Instance) (b : Nat) (fit : InputFits I b) where
  result : Action (globalWidth I b) (RawResult (globalWidth I b))
  represented : VerticesRep result.heap (global_large I b) result.value.vertices (Weighted.vertexCandidates I)
  count_eq : result.value.count=(Weighted.vertexCandidates I).length
  cache_rep : CacheRep I result.heap (global_large I b) result.value.cache (buildCache I).value
  context_rep : ContextRep I result.heap (global_large I b) result.value.context
  extended : Extension (constructCache I b fit).heap result.heap
  next_le : result.heap.next≤84*(N I+1)^2
  words_le : result.heap.allocatedWords≤600*(N I+1)^2
  charge : result.bitOperations≤120000000000*(N I+1)^2*(combinedWidth I b)^2

def assembleRawRun (I : Instance) (b : Nat) (fit : InputFits I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (cache_eq : cache=constructCache I b fit)
    (context : BitWork (Context (globalWidth I b))) (context_eq : context=readContext cache.heap (global_large I b) cache.value)
    (rep : ContextRep I cache.heap (global_large I b) context.value) (gen : RawStage I b cache.heap) : RawRun I b fit :=
  ⟨⟨⟨cache.value,gen.result.value,rawCount context.value,context.value⟩,gen.result.heap,
      cache.bitOperations+context.bitOperations+gen.result.bitOperations+16*fee (globalWidth I b)⟩,
    gen.represented,context_raw_count I cache.heap (global_large I b) context.value rep,
    by
      apply cache_rep_extension I gen.extended (global_large I b) cache.value (buildCache I).value
      rw [cache_eq]; exact cache_rep_exact I b fit,
    context_rep_extension I gen.extended (global_large I b) context.value rep,
    by rw [←cache_eq]; exact gen.extended,
    by
      have first : cache.heap.next≤52*N I+9 := by rw [cache_eq]; exact cache_next_bound I b fit
      have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
        simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
      have grow : N I+1≤(N I+1)^2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
      rw [gen.next_eq]
      omega,
    by
      have first : cache.heap.allocatedWords≤260*N I+46 := by rw [cache_eq]; exact cache_word_bound I b fit
      have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
        simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
      have grow : N I+1≤(N I+1)^2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
      rw [gen.words_eq]
      omega,
    by
      have ca : cache.bitOperations≤60000000000*(N I+1)*(combinedWidth I b)^2 := by rw [cache_eq]; exact cache_bit_bound I b fit
      have ctx : context.bitOperations=52*fee (globalWidth I b) := by rw [context_eq,read_context_cost]
      have g:=gen.charge
      have grow : N I+1≤(N I+1)^2 := by
        simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
      have one : 1≤(N I+1)^2:=Nat.one_le_pow _ _ (by omega)
      have c2:=Nat.mul_le_mul_right ((combinedWidth I b)^2) (Nat.mul_le_mul_left 60000000000 grow)
      have f:=global_fee_linear I b
      have coeff : 3000*(N I+1)^2+68≤3068*(N I+1)^2 := by omega
      have both:=Nat.mul_le_mul coeff f
      have norm : (3068*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=49088000000*(N I+1)^2*(combinedWidth I b)^2 := by
        calc
          _=(3068*16000000)*(N I+1)^2*(combinedWidth I b)^2 := by ac_rfl
          _=_ := rfl
      rw [norm] at both
      rw [ctx]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at ca c2 g both ⊢
      omega⟩

attribute [irreducible] assembleRawRun

def generateRaw (I : Instance) (b : Nat) (fit : InputFits I b) : RawRun I b fit :=
  let cache:=constructCache I b fit
  let context:=readContext cache.heap (global_large I b) cache.value
  let rep:=read_context_rep I cache.heap (global_large I b) cache.value (buildCache I).value (cache_rep_exact I b fit)
  let gen:=rawFromContext I b fit cache.heap context.value rep (by
    have count:=context_raw_count I cache.heap (global_large I b) context.value rep
    have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
        simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one] using vertex_quadratic_bound I
    have c:=cache_next_bound I b fit
    have cap:=vertex_arena_capacity I b
    have grow : N I+1≤(N I+1)^2 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
    change cache.heap.next≤52*N I+9 at c
    rw [count]; omega)
  assembleRawRun I b fit cache rfl context rfl rep gen

attribute [irreducible] generateRaw

def inspectVertices {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → BitWork (List Vertex)
  | 0,_ => ⟨[],4*fee q⟩
  | n+1,ptr =>
    let head:=getVertex H large ptr
    let tail:=inspectVertices H large n head.value.2
    ⟨head.value.1::tail.value,head.bitOperations+tail.bitOperations+6*fee q⟩

theorem inspect_vertices_exact {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) : (inspectVertices H large xs.length ptr).value=xs := by
  induction xs generalizing ptr with
  | nil => rfl
  | cons v vs ih =>
    have h:=vertices_head H large ptr v vs rep
    dsimp only [inspectVertices,List.length_cons]
    rw [h.1,ih _ h.2]

theorem raw_candidates_exact (I : Instance) (b : Nat) (fit : InputFits I b) :
    (inspectVertices (generateRaw I b fit).result.heap (global_large I b) (generateRaw I b fit).result.value.count
      (generateRaw I b fit).result.value.vertices).value=(PrepareBit.verticesBits I (buildCache I).value).value := by
  rw [(generateRaw I b fit).count_eq,inspect_vertices_exact _ _ _ _ (generateRaw I b fit).represented,
    vertices_bits_value,vertex_work_value,vertex_candidates_agree]

end VertexArena
end Ohlc
