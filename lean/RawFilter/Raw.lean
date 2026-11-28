import ChargedProducer.Vertices
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace Ohlc.RawFilter
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena ChargedProducer

/-- Reindex a width-parametric operation after supplying its runtime width. -/
def atWidth {F : Nat → Type} {q : Nat} (w : Nat) (width : w = q)
    (f : (k : Nat) → F k) : F q :=
  cast (congrArg F width) (f w)

def terminalAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (tail : Word q) →
    H.next+3<2^q → VStage H large [.terminal .live,.terminal .nonloss,.terminal .loss] tail 166 :=
  atWidth w width (fun k => @terminalGroup k)

def postsAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (n : Nat) → n<2^q →
    (tail : Word q) → H.next+2*n<2^q → VStage H large (postSequence n) tail (130*n+4) :=
  atWidth w width (fun k => @postGroups k)

def boundariesAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → (large : 12<2^q) → (source : Word q) → (m : Nat) →
    PriceCursor H large source m → (k : Nat) → k<2^q → (tail : Word q) →
    H.next+k*(m+1)<2^q → BoundariesStage H large source m k tail :=
  atWidth w width (fun k => @boundaryGroups k)

def assembleRawVerticesAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (z : Word (globalWidth I b)) (zeq : z=zeroWord (globalWidth I b))
    (terms : VStage H (global_large I b) [.terminal .live,.terminal .nonloss,.terminal .loss] z 166)
    (posts : VStage terms.result.heap (global_large I b) (postSequence ctx.parameters.count) terms.result.value
      (130*ctx.parameters.count+4))
    (boundaries : BoundariesStage posts.result.heap (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val
      (ctx.parameters.count+1) posts.result.value) : RawStage I b H :=
  ⟨⟨boundaries.result.value,boundaries.result.heap,
      terms.result.bitOperations+posts.result.bitOperations+boundaries.result.bitOperations+30*fee w⟩,
    by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      have empty : VerticesRep H (global_large I b) z [] := by rw [zeq]; exact .nil
      have tr:=terms.represented [] empty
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
      simp only [width]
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

def rawFromContextAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (room : H.next+rawCount ctx<2^(globalWidth I b)) : RawStage I b H :=
  have zero : cast (congrArg Word width) (zeroWord w) = zeroWord (globalWidth I b) := by
    subst w
    rfl
  let terms:=terminalAt w width H (global_large I b) (cast (congrArg Word width) (zeroWord w)) (by dsimp only [rawCount] at room; omega)
  let posts:=postsAt w width terms.result.heap (global_large I b) ctx.parameters.count (by
    have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
    rw [n]; have cap:=global_index_capacity I b; omega) terms.result.value (by
      rw [terms.next_eq]; dsimp only [rawCount] at room; simp only [List.length_cons,List.length_nil]; omega)
  let ext:=@extension_trans (globalWidth I b) H terms.result.heap posts.result.heap terms.extended posts.extended
  let cursor:=context_price_cursor I b fit H ctx rep
  let boundaries:=boundariesAt w width posts.result.heap (global_large I b) ctx.refs.critical ctx.refs.criticalCount.val
    (price_cursor_extension ext (global_large I b) _ _ cursor) (ctx.parameters.count+1) (by
      have n : ctx.parameters.count=N I:=congrArg ParameterData.count rep.1
      rw [n]; have cap:=global_index_capacity I b; omega) posts.result.value (by
      rw [posts.next_eq,terms.next_eq,post_sequence_length]
      dsimp only [rawCount] at room; simp only [List.length_cons,List.length_nil]; omega)
  assembleRawVerticesAt I b w width H ctx rep _ zero terms posts boundaries

def assembleRawRunAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (cache_eq : cache=constructCache I b fit)
    (context : BitWork (Context (globalWidth I b))) (context_eq : context=readContext cache.heap (global_large I b) cache.value)
    (rep : ContextRep I cache.heap (global_large I b) context.value) (gen : RawStage I b cache.heap) : RawRun I b fit :=
  ⟨⟨⟨cache.value,gen.result.value,rawCount context.value,context.value⟩,gen.result.heap,
      cache.bitOperations+context.bitOperations+gen.result.bitOperations+16*fee w⟩,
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
      simp only [width]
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


theorem raw_stage_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (room : H.next+rawCount ctx<2^(globalWidth I b)) :
    rawFromContextAt I b w width fit H ctx rep room=rawFromContext I b fit H ctx rep room := by
  subst w
  unfold rawFromContextAt rawFromContext terminalAt postsAt boundariesAt atWidth
  unfold assembleRawVerticesAt assembleRawVertices
  rfl

theorem assemble_raw_run_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit)
    (context : BitWork (Context (globalWidth I b))) (ceq : context=readContext cache.heap (global_large I b) cache.value)
    (rep : ContextRep I cache.heap (global_large I b) context.value) (gen : RawStage I b cache.heap) :
    assembleRawRunAt I b w width fit cache ce context ceq rep gen=
      assembleRawRun I b fit cache ce context ceq rep gen := by
  subst w
  unfold assembleRawRunAt assembleRawRun
  rfl


def rawFromCacheAt (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit) :
    RawRun I b fit :=
  let context:=contextAt I b w width cache.heap cache.value
  let ceq := context_at_exact I b w width cache.heap cache.value
  have rep : ContextRep I cache.heap (global_large I b) context.value := by
    change ContextRep I cache.heap (global_large I b) (contextAt I b w width cache.heap cache.value).value
    rw [ceq]
    exact read_context_rep I cache.heap (global_large I b) cache.value (buildCache I).value
      (by rw [ce]; exact cache_rep_exact I b fit)

  let gen:=rawFromContextAt I b w width fit cache.heap context.value rep (by
    have count:=context_raw_count I cache.heap (global_large I b) context.value rep
    have size : (Weighted.vertexCandidates I).length≤32*(N I+1)^2 := by
      simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul] using vertex_quadratic_bound I
    have c : cache.heap.next≤52*N I+9 := by rw [ce]; exact cache_next_bound I b fit
    have cap:=vertex_arena_capacity I b
    have grow : N I+1≤(N I+1)^2 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 1≤2 by decide)
    rw [count]; omega)
  assembleRawRunAt I b w width fit cache ce context ceq rep gen

theorem raw_from_cache_at_exact (I : Instance) (b : Nat) (fit : InputFits I b) (w : Nat) (width : w=globalWidth I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit) :
    rawFromCacheAt I b fit w width cache ce=generateRaw I b fit := by
  subst cache
  subst w
  unfold rawFromCacheAt generateRaw
  simp only [raw_stage_at_exact,assemble_raw_run_at_exact]
  rfl



/-- Local store schedule after the given cache exists. Its counter includes
    the cache-context read and raw record assembly. -/
theorem raw_from_cache_contract (I : Instance) (b : Nat) (fit : InputFits I b)
    (w : Nat) (width : w=globalWidth I b)
    (cache : Action (globalWidth I b) (Word (globalWidth I b))) (ce : cache=constructCache I b fit) :
    let out := rawFromCacheAt I b fit w width cache ce
    out=ChargedProducer.rawFromCache I b fit w width cache ce ∧
    out.result.value.cache=cache.value ∧
    ContextRep I out.result.heap (global_large I b) out.result.value.context ∧
    CacheRep I out.result.heap (global_large I b) cache.value (buildCache I).value ∧
    VerticesRep out.result.heap (global_large I b) out.result.value.vertices (Weighted.vertexCandidates I) ∧
    out.result.value.count=(Weighted.vertexCandidates I).length ∧
    Extension cache.heap out.result.heap ∧
    out.result.heap.next=cache.heap.next+out.result.value.count ∧
    out.result.heap.next<2^w ∧
    out.result.heap.allocatedWords=cache.heap.allocatedWords+7*out.result.value.count ∧
    out.result.bitOperations≤cache.bitOperations+49100000000*(N I+1)^2*(combinedWidth I b)^2 := by
  dsimp only
  have same := (raw_from_cache_at_exact I b fit w width cache ce).trans
    (ChargedProducer.raw_from_cache_exact I b fit w width cache ce).symm
  have readRep : ContextRep I cache.heap (global_large I b) (contextAt I b w width cache.heap cache.value).value := by
    rw [context_at_exact]
    apply read_context_rep I _ _ _ (buildCache I).value
    rw [ce]
    exact cache_rep_exact I b fit
  refine ⟨same, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold rawFromCacheAt assembleRawRunAt
    rfl
  · exact (rawFromCacheAt I b fit w width cache ce).context_rep
  · exact (rawFromCacheAt I b fit w width cache ce).cache_rep
  · exact (rawFromCacheAt I b fit w width cache ce).represented
  · exact (rawFromCacheAt I b fit w width cache ce).count_eq
  · subst cache
    exact (rawFromCacheAt I b fit w width _ rfl).extended
  · unfold rawFromCacheAt assembleRawRunAt
    dsimp only
    rw [context_raw_count I _ _ _ readRep]
    exact (rawFromContextAt I b w width fit _ _ _ _).next_eq
  · have h := (rawFromCacheAt I b fit w width cache ce).next_le
    have cap : 100*(N I+1)^2<2^w := by simpa only [width] using vertex_arena_capacity I b
    omega
  · unfold rawFromCacheAt assembleRawRunAt
    dsimp only
    rw [context_raw_count I _ _ _ readRep]
    exact (rawFromContextAt I b w width fit _ _ _ _).words_eq
  · have read : (contextAt I b w width cache.heap cache.value).bitOperations=
        52*fee (globalWidth I b) := by rw [context_at_exact,read_context_cost]
    have bound (stage : RawStage I b cache.heap) :
        cache.bitOperations+(contextAt I b w width cache.heap cache.value).bitOperations+
            stage.result.bitOperations+16*fee w ≤
          cache.bitOperations+49100000000*(N I+1)^2*(combinedWidth I b)^2 := by
      rw [read,width]
      have g := stage.charge
      have one : 1≤(N I+1)^2 := Nat.one_le_pow _ _ (by omega)
      have m := Nat.mul_le_mul (show 3000*(N I+1)^2+68≤3068*(N I+1)^2 by omega) (global_fee_linear I b)
      have norm : (3068*(N I+1)^2)*(16000000*(combinedWidth I b)^2)=
          49088000000*(N I+1)^2*(combinedWidth I b)^2 := by
        calc
          _=(3068*16000000)*(N I+1)^2*(combinedWidth I b)^2 := by ac_rfl
          _=_ := rfl
      rw [norm] at m
      simp only [Nat.add_mul,Nat.mul_assoc] at m g ⊢
      omega


    unfold rawFromCacheAt assembleRawRunAt
    exact bound _

end Ohlc.RawFilter
