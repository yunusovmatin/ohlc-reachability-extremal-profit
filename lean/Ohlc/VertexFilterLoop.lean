import Ohlc.VertexFilterStep

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

theorem vertex_total_capacity (I : Instance) (b : Nat) : 300*(N I+1)^2<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have grow:=Nat.pow_le_pow_right (show 0<N I+1 by omega) (show 2≤3 by decide)
  have pos : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

def initialFilter (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) : FilterState I b fit raw :=
  ⟨raw.result.heap,raw.result.value.vertices,raw.result.value.count,zeroWord _,0,
    Nat.le_of_eq raw.count_eq,
    ⟨[],Weighted.vertexCandidates I,by simp,raw.count_eq.symm,raw.represented,.nil,rfl⟩,
    raw.cache_rep,extension_refl _,by rw [raw.count_eq]; simp,by rw [raw.count_eq]; simp,
    by
      have cap:=vertex_total_capacity I b
      have first:=raw.next_le
      have size:=vertex_quadratic_bound I
      have count : raw.result.value.count≤32*(N I+1)^2 := by
        rw [raw.count_eq]; simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul] using size
      omega⟩

structure FilterExecution (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (n : Nat) where
  state : FilterState I b fit raw
  remaining_eq : state.remaining=s.remaining-n
  extended : Extension s.heap state.heap
  cost : Nat
  charge : cost≤n*(1000*(N I+1)*fee (globalWidth I b))+4*fee (globalWidth I b)

def assembleExecution (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (n : Nat) (bound : n+1≤s.remaining)
    (step : FilterStep I b fit raw s) (tail : FilterExecution I b fit raw step.state n) :
    FilterExecution I b fit raw s (n+1) :=
  ⟨tail.state,by rw [tail.remaining_eq,step.remaining_eq]; omega,
    @extension_trans (globalWidth I b) s.heap step.state.heap tail.state.heap step.extended tail.extended,
    step.cost+tail.cost+10*fee (globalWidth I b),
    by have h:=step.charge; have t:=tail.charge
       simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleExecution

def consumeFilter (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    (n : Nat) → (s : FilterState I b fit raw) → n≤s.remaining → FilterExecution I b fit raw s n
  | 0,s,_ => ⟨s,by simp,extension_refl _,4*fee (globalWidth I b),by simp⟩
  | n+1,s,bound =>
    let step:=filterStep I b fit raw s (by omega)
    let tail:=consumeFilter I b fit raw n step.state (by rw [step.remaining_eq]; omega)
    assembleExecution I b fit raw s n bound step tail

attribute [irreducible] consumeFilter

def fullFilter (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count :=
  consumeFilter I b fit raw raw.result.value.count (initialFilter I b fit raw) (Nat.le_refl _)

attribute [irreducible] fullFilter

theorem full_filter_empty (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    (fullFilter I b fit raw).state.remaining=0 := by
  have eq:=(fullFilter I b fit raw).remaining_eq
  change (fullFilter I b fit raw).state.remaining=raw.result.value.count-raw.result.value.count at eq
  simpa using eq

theorem full_filter_stack (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) :
    VerticesRep (fullFilter I b fit raw).state.heap (global_large I b) (fullFilter I b fit raw).state.output
      (((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).reverse) ∧
    (fullFilter I b fit raw).state.accepted=((Weighted.vertexCandidates I).filter (fun v=>decide (vertexValid I v))).length := by
  obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=(fullFilter I b fit raw).state.certificate
  rw [full_filter_empty] at len
  have nil:=List.length_eq_zero_iff.mp len
  subst suffix
  simp only [List.append_nil] at eq
  rw [←eq] at out count
  exact ⟨out,count⟩

theorem filter_prefix_invariant (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (n : Nat) (bound : n≤raw.result.value.count) :
    let run:=consumeFilter I b fit raw n (initialFilter I b fit raw) bound
    VerticesRep run.state.heap (global_large I b) run.state.source ((Weighted.vertexCandidates I).drop n) ∧
    VerticesRep run.state.heap (global_large I b) run.state.output
      ((((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))).reverse) ∧
    run.state.accepted=(((Weighted.vertexCandidates I).take n).filter (fun v=>decide (vertexValid I v))).length ∧
    Extension raw.result.heap run.state.heap := by
  let run:=consumeFilter I b fit raw n (initialFilter I b fit raw) bound
  obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=run.state.certificate
  have remain:=run.remaining_eq
  change run.state.remaining=raw.result.value.count-n at remain
  have length_eq:=congrArg List.length eq
  rw [List.length_append,len,remain,←raw.count_eq] at length_eq
  have plen : pref.length=n := by omega
  have take : (Weighted.vertexCandidates I).take n=pref := by rw [eq,←plen]; simp
  have drop : (Weighted.vertexCandidates I).drop n=suffix := by rw [eq,←plen]; simp
  change VerticesRep _ _ _ _ ∧ VerticesRep _ _ _ _ ∧ _ ∧ _
  rw [take,drop]
  exact ⟨rep,out,count,run.state.extended⟩

end VertexArena
end Ohlc
