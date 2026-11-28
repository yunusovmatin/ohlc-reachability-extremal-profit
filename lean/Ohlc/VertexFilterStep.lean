import Ohlc.VertexCheckerRoot

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

/-- During the streaming pass the accepted prefix is stored in reverse order.
    This is an explicit output-stack representation, not a free decoder. A
    separate stored reversal is required before publishing a filtered list. -/
def FilterCertificate (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q)
    (source : Word q) (remaining : Nat) (output : Word q) (accepted : Nat) : Prop :=
  ∃pref suffix,Weighted.vertexCandidates I=pref++suffix ∧ suffix.length=remaining ∧
    VerticesRep H large source suffix ∧
    VerticesRep H large output ((pref.filter (fun v=>decide (vertexValid I v))).reverse) ∧
    accepted=(pref.filter (fun v=>decide (vertexValid I v))).length

structure FilterState (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit) where
  heap : Heap (globalWidth I b)
  source : Word (globalWidth I b)
  remaining : Nat
  output : Word (globalWidth I b)
  accepted : Nat
  remaining_le : remaining≤(Weighted.vertexCandidates I).length
  certificate : FilterCertificate I heap (global_large I b) source remaining output accepted
  cache_rep : CacheRep I heap (global_large I b) raw.result.value.cache (buildCache I).value
  extended : Extension raw.result.heap heap
  next_eq : heap.next=raw.result.heap.next+((Weighted.vertexCandidates I).length-remaining)
  words_eq : heap.allocatedWords=raw.result.heap.allocatedWords+7*((Weighted.vertexCandidates I).length-remaining)
  capacity : heap.next+2*remaining+accepted<2^(globalWidth I b)

theorem filter_read_fields (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (positive : 0<s.remaining) :
    VertexFields I (getVertex s.heap (global_large I b) s.source).value.1 := by
  obtain ⟨pref,suffix,eq,len,rep,out,count⟩:=s.certificate
  cases suffix with
  | nil => simp at len; omega
  | cons v vs =>
    have h:=vertices_head s.heap (global_large I b) s.source v vs rep
    rw [h.1]
    apply vertex_candidate_fields I v
    rw [eq]
    exact List.mem_append_right pref List.mem_cons_self

structure StoredVertexStage {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+7
  extended : Extension H result.heap
  represented : ∀vs,VerticesRep H large tail vs → VerticesRep result.heap large result.value (v::vs)
  charge : result.bitOperations≤48*fee q

def storedVertexStage {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fits : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : StoredVertexStage H large v tail :=
  ⟨putVertex H large v fits tail room,put_vertex_next H large v fits tail room,
    put_vertex_words H large v fits tail room,put_vertex_extension H large v fits tail room,
    by
      intro vs rep
      exact .cons _ _ _ v vs (put_vertex_rep H large v fits tail room) (decode_encode_vertex large v fits)
        (vertices_rep_extension (put_vertex_extension H large v fits tail room) large tail vs rep),
    put_vertex_cost H large v fits tail room⟩

attribute [irreducible] storedVertexStage

structure FilterStep (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) where
  state : FilterState I b fit raw
  remaining_eq : state.remaining=s.remaining-1
  extended : Extension s.heap state.heap
  cost : Nat
  charge : cost≤900*(N I+1)*fee (globalWidth I b)

def assembleFilterStep (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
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
  refine ⟨state,rfl,node.extended,read.bitOperations+checked.bitOperations+node.result.bitOperations+20*fee (globalWidth I b),?_⟩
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

attribute [irreducible] assembleFilterStep

def filterStep (I : Instance) (b : Nat) (fit : InputFits I b) (raw : RawRun I b fit)
    (s : FilterState I b fit raw) (positive : 0<s.remaining) : FilterStep I b fit raw s :=
  let read:=getVertex s.heap (global_large I b) s.source
  let checked:=checkStored s.heap (global_large I b) raw.result.value.cache s.source
  let node:=storedVertexStage s.heap (global_large I b) read.value.1
    (fields_vertex_fits I b fit read.value.1 (filter_read_fields I b fit raw s positive)) s.output (by
      have cap:=s.capacity; omega)
  assembleFilterStep I b fit raw s positive read rfl checked rfl node

attribute [irreducible] filterStep

end VertexArena
end Ohlc
