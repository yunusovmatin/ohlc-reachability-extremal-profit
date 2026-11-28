import RawFilter.Raw
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 350000
namespace Ohlc.RawFilter
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def getVertexAt {q : Nat} (w : Nat) (same : w=q) :
    Heap q → 12<2^q → Word q → BitWork (Vertex × Word q) :=
  atWidth w same (fun k => @getVertex k)

def checkStoredAt {q : Nat} (w : Nat) (same : w=q) :
    Heap q → 12<2^q → Word q → Word q → BitWork Bool :=
  atWidth w same (fun k => @checkStored k)

def storedVertexAt {q : Nat} (w : Nat) (same : w=q) :
    (H : Heap q) → (large : 12<2^q) → (v : Vertex) → VertexFits q v →
    (tail : Word q) → H.next+1<2^q → StoredVertexStage H large v tail :=
  atWidth w same (fun k => @storedVertexStage k)

theorem get_vertex_at_exact {q : Nat} (w : Nat) (same : w=q) :
    getVertexAt w same=getVertex (q:=q) := by
  subst w
  rfl

theorem check_stored_at_exact {q : Nat} (w : Nat) (same : w=q) :
    checkStoredAt w same=checkStored (q:=q) := by
  subst w
  rfl

def zeroAt {q : Nat} (w : Nat) (same : w=q) : Word q :=
  atWidth w same zeroWord

theorem zero_at_exact {q : Nat} (w : Nat) (same : w=q) : zeroAt w same=zeroWord q := by
  subst w
  rfl

def assembleFilterStepAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (positive : 0<s.remaining)
    (read : BitWork (Vertex × Word (globalWidth I b))) (read_eq : read=getVertex s.heap (global_large I b) s.source)
    (checked : BitWork Bool) (checked_eq : checked=checkStored s.heap (global_large I b) raw.result.value.cache s.source)
    (node : StoredVertexStage s.heap (global_large I b) read.value.1 s.output) : FilterStep I b fit raw s := by
  let accepted:=if checked.value=true then s.accepted+1 else s.accepted
  let output:=if checked.value=true then node.result.value else s.output
  have semantic : checked.value=true ↔ vertexValid I read.value.1 := by
    obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=s.certificate
    cases suffix with
    | nil => simp at len; omega
    | cons v vs =>
      have h:=vertices_head s.heap (global_large I b) s.source v vs rep
      rw [checked_eq,read_eq,h.1]
      exact checked_stored_value I s.heap (global_large I b) _ _ _ s.cache_rep v vs rep
  have certificate : FilterCertificate I node.result.heap (global_large I b) read.value.2 (s.remaining-1) output accepted := by
    obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=s.certificate
    cases suffix with
    | nil => simp at len; omega
    | cons v vs =>
      have h:=vertices_head s.heap (global_large I b) s.source v vs rep
      rw [←read_eq] at h
      refine ⟨pref++[v],vs,?_,?_,?_,?_,?_⟩
      · simpa only [List.append_assoc,List.cons_append,List.nil_append] using eq
      · simp only [List.length_cons] at len; omega
      · exact vertices_rep_extension node.extended (global_large I b) read.value.2 vs h.2
      · by_cases keep : checked.value=true
        · have valid : vertexValid I v := by simpa only [h.1] using semantic.mp keep
          have new:=node.represented _ out
          dsimp only [output]; rw [if_pos keep]
          simpa [List.filter_append,valid,List.reverse_append,h.1] using new
        · have invalid : ¬vertexValid I v := by
            intro yes; apply keep; apply semantic.mpr; rw [h.1]; exact yes
          dsimp only [output]; rw [if_neg keep]
          simpa [List.filter_append,invalid] using vertices_rep_extension node.extended (global_large I b) s.output _ out
      · by_cases keep : checked.value=true
        · have valid : vertexValid I v := by simpa only [h.1] using semantic.mp keep
          dsimp only [accepted]; rw [if_pos keep,count]
          simp [List.filter_append,valid]
        · have invalid : ¬vertexValid I v := by
            intro yes; apply keep; apply semantic.mpr; rw [h.1]; exact yes
          dsimp only [accepted]; rw [if_neg keep,count]
          simp [List.filter_append,invalid]
  let state : FilterState I b fit raw:=
    ⟨node.result.heap,read.value.2,s.remaining-1,output,accepted,by have h:=s.remaining_le; omega,
      certificate,cache_rep_extension I node.extended (global_large I b) _ _ s.cache_rep,
      @extension_trans (globalWidth I b) raw.result.heap s.heap node.result.heap s.extended node.extended,
      by rw [node.next_eq,s.next_eq]; have h:=s.remaining_le; omega,
      by rw [node.words_eq,s.words_eq]; have h:=s.remaining_le; omega,
      by
        rw [node.next_eq]
        have room:=s.capacity
        dsimp only [accepted]
        split <;> omega⟩
  refine ⟨state,rfl,node.extended,read.bitOperations+checked.bitOperations+node.result.bitOperations+20*fee w,?_⟩
  simp only [width]
  have r : read.bitOperations=17*fee (globalWidth I b) := by rw [read_eq,get_vertex_cost]
  have c : checked.bitOperations≤800*(N I+1)*fee (globalWidth I b) := by
    obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=s.certificate
    cases suffix with
    | nil => simp at len; omega
    | cons v vs =>
      have fields:=vertex_candidate_fields I v (by rw [eq]; exact List.mem_append_right pref List.mem_cons_self)
      rw [checked_eq]
      exact checked_stored_cost I b fit s.heap _ _ _ s.cache_rep v vs rep fields
  have n:=node.charge
  rw [r]
  simp only [Nat.add_mul,Nat.mul_assoc] at c ⊢; omega

set_option maxHeartbeats 150000 in
def filterStepAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (positive : 0<s.remaining) : FilterStep I b fit raw s := by
  let read := getVertexAt w width s.heap (global_large I b) s.source
  have re : read=getVertex s.heap (global_large I b) s.source := by
    exact congrArg (fun f => f s.heap (global_large I b) s.source) (get_vertex_at_exact w width)
  let checked := checkStoredAt w width s.heap (global_large I b) raw.result.value.cache s.source
  have ec : checked=checkStored s.heap (global_large I b) raw.result.value.cache s.source := by
    exact congrArg (fun f => f s.heap (global_large I b) raw.result.value.cache s.source) (check_stored_at_exact w width)
  have vf : VertexFits (globalWidth I b) read.value.1 :=
    Eq.mpr (congrArg (fun r : BitWork (Vertex × Word (globalWidth I b)) =>
      VertexFits (globalWidth I b) r.value.1) re)
      (fields_vertex_fits I b fit _ (filter_read_fields I b fit raw s positive))
  have room : s.heap.next+1<2^(globalWidth I b) := by
    have cap:=s.capacity
    omega
  let node := storedVertexAt w width s.heap (global_large I b) read.value.1 vf s.output room
  exact assembleFilterStepAt I b w width fit raw s positive read re checked ec node

def initialFilterAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit) : FilterState I b fit raw :=
  ⟨raw.result.heap,raw.result.value.vertices,raw.result.value.count,zeroAt w width,0,
    Nat.le_of_eq raw.count_eq,
    ⟨[],Weighted.vertexCandidates I,by simp,raw.count_eq.symm,raw.represented,by rw [zero_at_exact]; exact .nil,rfl⟩,
    raw.cache_rep,extension_refl _,by rw [raw.count_eq]; simp,by rw [raw.count_eq]; simp,
    by
      have cap:=vertex_total_capacity I b
      have first:=raw.next_le
      have size:=vertex_quadratic_bound I
      have count : raw.result.value.count≤32*(N I+1)^2 := by
        rw [raw.count_eq]; simpa only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.one_mul] using size
      omega⟩

def assembleExecutionAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (n : Nat) (bound : n+1≤s.remaining)
    (step : FilterStep I b fit raw s) (tail : FilterExecution I b fit raw step.state n) :
    FilterExecution I b fit raw s (n+1) :=
  ⟨tail.state,by rw [tail.remaining_eq,step.remaining_eq]; omega,
    @extension_trans (globalWidth I b) s.heap step.state.heap tail.state.heap step.extended tail.extended,
    step.cost+tail.cost+10*fee w,
    by simp only [width]; have h:=step.charge; have t:=tail.charge
       simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

def consumeFilterAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b) (fit : InputFits I b) (raw : RawRun I b fit) :
    (n : Nat) → (s : FilterState I b fit raw) → n≤s.remaining → FilterExecution I b fit raw s n
  | 0,s,_ => ⟨s,by simp,extension_refl _,4*fee w,by simp [width]⟩
  | n+1,s,bound =>
    let step:=filterStepAt I b w width fit raw s (by omega)
    let tail:=consumeFilterAt I b w width fit raw n step.state (by rw [step.remaining_eq]; omega)
    assembleExecutionAt I b w width fit raw s n bound step tail


theorem filter_step_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) (s : FilterState I b fit raw)
    (positive : 0<s.remaining) :
    filterStepAt I b w width fit raw s positive=filterStep I b fit raw s positive := by
  subst w
  unfold filterStepAt filterStep getVertexAt checkStoredAt storedVertexAt atWidth
  unfold assembleFilterStepAt assembleFilterStep
  rfl

theorem initial_filter_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) :
    initialFilterAt I b w width fit raw=initialFilter I b fit raw := by
  subst w
  rfl

theorem inherited_filter_zero (I : Instance) (b : Nat) (fit : InputFits I b)
    (raw : RawRun I b fit) (s : FilterState I b fit raw) (bound : 0≤s.remaining) :
    consumeFilter I b fit raw 0 s bound =
      ⟨s,by simp,extension_refl _,4*fee (globalWidth I b),by simp⟩ := by
  with_unfolding_all rfl

theorem inherited_filter_succ (I : Instance) (b : Nat) (fit : InputFits I b)
    (raw : RawRun I b fit) (n : Nat) (s : FilterState I b fit raw) (bound : n+1≤s.remaining) :
    consumeFilter I b fit raw (n+1) s bound =
      let step:=filterStep I b fit raw s (by omega)
      let tail:=consumeFilter I b fit raw n step.state (by rw [step.remaining_eq]; omega)
      assembleExecution I b fit raw s n bound step tail := by
  with_unfolding_all rfl

theorem assemble_execution_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) (s : FilterState I b fit raw)
    (n : Nat) (bound : n+1≤s.remaining) (step : FilterStep I b fit raw s)
    (tail : FilterExecution I b fit raw step.state n) :
    assembleExecutionAt I b w width fit raw s n bound step tail =
      assembleExecution I b fit raw s n bound step tail := by
  subst w
  unfold assembleExecutionAt assembleExecution
  rfl

theorem consume_filter_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) (n : Nat)
    (s : FilterState I b fit raw) (bound : n≤s.remaining) :
    consumeFilterAt I b w width fit raw n s bound=consumeFilter I b fit raw n s bound := by
  subst w
  induction n generalizing s with
  | zero => rw [consumeFilterAt, inherited_filter_zero]
  | succ n ih =>
    rw [consumeFilterAt, inherited_filter_succ]
    dsimp only
    rw [assemble_execution_at_exact,ih]
    exact congrArg (fun (step : FilterStep I b fit raw s) =>
      assembleExecution I b fit raw s n bound step
        (consumeFilter I b fit raw n step.state (by rw [step.remaining_eq]; omega)))
      (filter_step_at_exact I b (globalWidth I b) rfl fit raw s (by omega))


def fullFilterAt (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) :
    FilterExecution I b fit raw (initialFilter I b fit raw) raw.result.value.count :=
  let source := initialFilterAt I b w width fit raw
  let run := consumeFilterAt I b w width fit raw raw.result.value.count source (Nat.le_refl _)
  cast (congrArg (fun s => FilterExecution I b fit raw s raw.result.value.count)
    (initial_filter_at_exact I b w width fit raw)) run

private theorem inherited_filter_transport (I : Instance) (b : Nat) (fit : InputFits I b)
    (raw : RawRun I b fit) (n : Nat) (new old : FilterState I b fit raw)
    (eq : new=old) (newFuel : n≤new.remaining) (oldFuel : n≤old.remaining) :
    cast (congrArg (fun s => FilterExecution I b fit raw s n) eq)
      (consumeFilter I b fit raw n new newFuel) =
      consumeFilter I b fit raw n old oldFuel := by
  cases eq
  rfl

theorem full_filter_at_exact (I : Instance) (b : Nat) (w : Nat) (width : w=globalWidth I b)
    (fit : InputFits I b) (raw : RawRun I b fit) :
    fullFilterAt I b w width fit raw=fullFilter I b fit raw := by
  unfold fullFilterAt fullFilter
  dsimp only
  rw [consume_filter_at_exact]
  exact inherited_filter_transport I b fit raw raw.result.value.count _ _
    (initial_filter_at_exact I b w width fit raw) _ _

end Ohlc.RawFilter
