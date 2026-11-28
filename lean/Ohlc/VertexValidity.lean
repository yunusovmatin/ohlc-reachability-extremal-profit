import Ohlc.VertexPriceReads

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

structure Context (q : Nat) where
  refs : CacheRefs q
  parameters : ParameterData

def readContext {q : Nat} (H : Heap q) (large : 12<2^q) (cache : Word q) : BitWork (Context q) :=
  let refs:=getCache H large cache
  let parameters:=getParameters H large refs.value.parameters
  ⟨⟨refs.value,parameters.value⟩,refs.bitOperations+parameters.bitOperations+16*fee q⟩

def ContextRep (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) : Prop :=
  ctx.parameters=originalParameters I ∧
  PricesRep H large ctx.refs.prices (observedPrices I.bars) ∧
  PricesRep H large ctx.refs.critical I.critical ∧ ctx.refs.criticalCount.val=I.critical.length

theorem read_context_rep (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (C : Cache I) (rep : CacheRep I H large ptr C) : ContextRep I H large (readContext H large ptr).value := by
  obtain ⟨refs,header,params,prices,critical,count⟩:=rep
  dsimp only [readContext,ContextRep]
  rw [get_cache_value H large ptr refs header,get_parameters_value H large refs.parameters _ params]
  refine ⟨?_,?_,?_,?_⟩
  · rw [C.size_eq]; rfl
  · rw [←C.bars_eq]; exact prices
  · rw [←C.critical_eq]; exact critical
  · rw [←C.critical_eq]; exact count

theorem read_context_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (readContext H large ptr).bitOperations=52*fee q := by
  dsimp only [readContext]; rw [get_cache_cost,get_parameters_cost]; omega

theorem context_rep_extension (I : Instance) {q : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) : ContextRep I J large ctx :=
  ⟨rep.1,prices_rep_extension ext large _ _ rep.2.1,prices_rep_extension ext large _ _ rep.2.2.1,rep.2.2.2⟩

def liveGuard (q : Nat) (E d p : Int) : Live → BitWork Bool
  | .waiting => ⟨decide (p<E),school (intWidth p) (intWidth E)+8*fee q⟩
  | .active h =>
    let sum:=addBits p d
    let limit:=subBits sum.value 1
    let lowerE:=compareBits E h
    let lowerP:=compareBits p h
    let upper:=compareBits h limit.value
    ⟨lowerE.value && lowerP.value && upper.value,
      sum.bitOperations+limit.bitOperations+lowerE.bitOperations+lowerP.bitOperations+upper.bitOperations+20*fee q⟩

theorem live_guard_value (P : Params) (q : Nat) (p : Int) (l : Live) :
    (liveGuard q P.E P.d p l).value=true ↔ l.valid P p := by
  cases l with
  | waiting => simp [liveGuard,Live.valid]
  | active h =>
    simp only [liveGuard,Live.valid,compareBits,addBits,subBits,Bool.and_eq_true,decide_eq_true_eq]
    omega

theorem boundary_profile_fits (I : Instance) (b : Nat) (fit : InputFits I b) (i : Nat) :
    ProfileFits (globalWidth I b) (boundaryPrice I i) I.params.d := by
  intro x hx
  have mag:=profile_magnitude (boundaryPrice I i) I.params.d (2^b)
    (boundary_magnitude I b fit i) (Nat.le_of_lt (input_distance_magnitude I b fit)) x hx
  have pow:=Nat.pow_le_pow_right (by decide : 0<2) (global_width_covers_price I b)
  have small : 2*(2^b)+1<2^(b+4) := by
    rw [Nat.pow_add]
    change 2*(2^b)+1<(2^b)*16
    have pos:=Nat.two_pow_pos b
    omega
  exact Nat.lt_of_le_of_lt mag (Nat.lt_of_lt_of_le small pow)

theorem live_guard_cost (I : Instance) (b : Nat) (fit : InputFits I b) (i : Nat) (l : Live)
    (peak : Fits (globalWidth I b) (.finite (livePeak l))) :
    (liveGuard (globalWidth I b) I.params.E I.params.d (boundaryPrice I i) l).bitOperations≤25*fee (globalWidth I b) := by
  have all:=boundary_profile_fits I b fit i
  have pf:=all (boundaryPrice I i) (by simp [profileValues])
  have sf:=all (boundaryPrice I i+I.params.d) (by simp [profileValues])
  have lf:=all (boundaryPrice I i+I.params.d-1) (by simp [profileValues])
  have ef:=(original_parameters_fit I b fit).1
  have df:=(original_parameters_fit I b fit).2.1
  dsimp only [originalParameters] at ef df
  have one : Fits (globalWidth I b) (.finite 1) := by
    change 1<2^(globalWidth I b); have h:=global_large I b; omega
  cases l with
  | waiting =>
    have c:=fits_school_fee (global_large I b) _ _ pf ef
    dsimp only [liveGuard]; omega
  | active h =>
    have a:=fits_school_fee (global_large I b) _ _ pf df
    have c:=fits_school_fee (global_large I b) _ _ sf one
    have d:=fits_school_fee (global_large I b) I.params.E h ef peak
    have e:=fits_school_fee (global_large I b) (boundaryPrice I i) h pf peak
    have f:=fits_school_fee (global_large I b) h (boundaryPrice I i+I.params.d-1) peak lf
    dsimp only [liveGuard,compareBits,addBits,subBits]; omega

def storedRetained {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) : Live → BitWork Bool
  | .waiting => ⟨true,4*fee q⟩
  | .active h => storedMember H large ctx.refs.criticalCount.val ctx.refs.critical h

def storedValid {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) : Vertex → BitWork Bool
  | .boundary i l =>
    let p:=readBoundary H large ctx.parameters.count ctx.refs.prices i
    let retained:=storedRetained H large ctx l
    let live:=liveGuard q ctx.parameters.E ctx.parameters.d p.value l
    let index:=decide (i≤ctx.parameters.count)
    ⟨index && retained.value && live.value,
      p.bitOperations+retained.bitOperations+live.bitOperations+20*fee q⟩
  | .postLoss i _ => ⟨decide (i<ctx.parameters.count),8*fee q⟩
  | .terminal _ => ⟨true,4*fee q⟩

theorem stored_valid_value (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q)
    (rep : ContextRep I H large ctx) (v : Vertex) : (storedValid H large ctx v).value=true ↔ vertexValid I v := by
  cases v with
  | boundary i l =>
    have n : ctx.parameters.count=N I := congrArg ParameterData.count rep.1
    have e : ctx.parameters.E=I.params.E := congrArg ParameterData.E rep.1
    have d : ctx.parameters.d=I.params.d := congrArg ParameterData.d rep.1
    have p : (readBoundary H large ctx.parameters.count ctx.refs.prices i).value=boundaryPrice I i := by
      rw [n]; exact boundary_stored_value I H large ctx.refs.prices rep.2.1 i
    have ret : (storedRetained H large ctx l).value=true ↔ liveRetained I l := by
      cases l with
      | waiting => simp [storedRetained,liveRetained]
      | active h =>
        dsimp only [storedRetained,liveRetained]
        rw [rep.2.2.2]
        exact stored_member_value H large I.critical ctx.refs.critical rep.2.2.1 h
    dsimp only [storedValid,vertexValid]
    rw [p,e,d]
    simp only [Bool.and_eq_true,decide_eq_true_eq,ret,n,live_guard_value,and_assoc]
  | postLoss i z =>
    have n : ctx.parameters.count=N I := congrArg ParameterData.count rep.1
    simp only [storedValid,vertexValid,decide_eq_true_eq,n]
  | terminal t => simp [storedValid,vertexValid]

theorem fields_vertex_fits (I : Instance) (b : Nat) (fit : InputFits I b) (v : Vertex)
    (fields : VertexFields I v) : VertexFits (globalWidth I b) v := by
  have cap:=global_index_capacity I b
  cases v with
  | boundary i l =>
    refine ⟨by have h:=fields.1; dsimp only [vertexIndex]; omega,?_⟩
    cases l with
    | waiting => exact zero_word_fits _
    | active h => exact critical_word_fits I b fit h fields.2
  | postLoss i z => exact ⟨by change i<N I at fields; dsimp only [vertexIndex]; omega,zero_word_fits _⟩
  | terminal t => exact ⟨by dsimp only [vertexIndex]; omega,zero_word_fits _⟩

theorem stored_valid_cost (I : Instance) (b : Nat) (fit : InputFits I b) (H : Heap (globalWidth I b))
    (ctx : Context (globalWidth I b)) (rep : ContextRep I H (global_large I b) ctx)
    (v : Vertex) (fields : VertexFields I v) :
    (storedValid H (global_large I b) ctx v).bitOperations≤700*(N I+1)*fee (globalWidth I b) := by
  have n : ctx.parameters.count=N I := congrArg ParameterData.count rep.1
  have e : ctx.parameters.E=I.params.E := congrArg ParameterData.E rep.1
  have d : ctx.parameters.d=I.params.d := congrArg ParameterData.d rep.1
  have m:=instance_critical_bound I
  have all : ∀h∈I.critical,Fits (globalWidth I b) (.finite h) := fun h hh=>critical_word_fits I b fit h hh
  cases v with
  | boundary i l =>
    have p:=(read_boundary_cost H (global_large I b) ctx.parameters.count ctx.refs.prices i)
    rw [n] at p
    have pv : (readBoundary H (global_large I b) ctx.parameters.count ctx.refs.prices i).value=boundaryPrice I i := by
      rw [n]; exact boundary_stored_value I H (global_large I b) ctx.refs.prices rep.2.1 i
    have peak:=retained_word_fits I b fit l fields.2
    have live:=live_guard_cost I b fit i l peak
    have retain : (storedRetained H (global_large I b) ctx l).bitOperations≤(20*I.critical.length+4)*fee (globalWidth I b) := by
      cases l with
      | waiting => dsimp only [storedRetained]; simp only [Nat.add_mul]; omega
      | active h =>
        dsimp only [storedRetained]
        rw [rep.2.2.2]
        exact stored_member_cost H (global_large I b) I.critical ctx.refs.critical rep.2.2.1 h peak all
    dsimp only [storedValid]
    rw [pv,e,d,n]
    have scale:=Nat.mul_le_mul_right (fee (globalWidth I b)) (show 20*I.critical.length≤20*(24*N I+3) by
      change I.critical.length≤24*N I+3 at m; omega)
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at p retain live scale ⊢; omega
  | postLoss i z => dsimp only [storedValid]; simp only [Nat.add_mul,Nat.mul_assoc]; omega
  | terminal t => dsimp only [storedValid]; simp only [Nat.add_mul,Nat.mul_assoc]; omega

end VertexArena
end Ohlc
