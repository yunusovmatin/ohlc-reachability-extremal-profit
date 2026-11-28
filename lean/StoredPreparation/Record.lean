import StoredPreparation.RankBounds

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace Ohlc
namespace StoredPreparation
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena

structure Fields (q : Nat) where
  vertices : Word q
  count : Word q
  zero : Word q
  one : Word q
  labels : Word q
  start : Word q
  finish : Word q
  index : Word q
  cache : Word q
  component : Word q
  padding : Word q
  negative : Word q

def field {q : Nat} (f : Fields q) (i : Fin 12) : Word q :=
  match i.val with
  | 0=>f.vertices | 1=>f.count | 2=>f.zero | 3=>f.one | 4=>f.labels | 5=>f.start
  | 6=>f.finish | 7=>f.index | 8=>f.cache | 9=>f.component | 10=>f.padding | _=>f.negative

def componentNumber : Component→Nat
  | .markedLive=>0 | .markedNonloss=>1 | .markedLoss=>2 | .quotaNonloss=>3 | .quotaLoss=>4

def componentWord {q : Nat} (large : 12<2^q) (c : Component) : Word q:=
  ⟨componentNumber c,by cases c <;> dsimp [componentNumber] <;> omega⟩

def flagWord {q : Nat} (large : 12<2^q) (b : Bool) : Word q:=⟨if b then 1 else 0,by split <;> omega⟩

def finishIndex {q : Nat} (p : IndexPacket q) : Terminal→Word q
  | .live=>p.live | .nonloss=>p.nonloss | .loss=>p.loss

def offset {q : Nat} (space : 14<2^q) (i : Fin 12) : Word q:=⟨i.val+2,by have h:=i.isLt;omega⟩

structure Node {q : Nat} (H : Heap q) (ref : Word q) (space : 14<2^q) (f : Fields q) : Prop where
  live : ref.val<H.next
  tag : (H.memory ref (zeroWord q)).val=12
  length : (H.memory ref ⟨1,by omega⟩).val=12
  contents : ∀i : Fin 12,H.memory ref (offset space i)=field f i

def store {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨12,by omega⟩ 12 space room (fun i=>⟨field f i,2*fee q⟩)

theorem store_node {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) :
    Node (store H space f room).heap (store H space f room).value space f := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [store];rw [allocate_id,allocate_next];omega
  · dsimp only [store];rw [allocate_tag]
  · exact allocate_length H ⟨12,by omega⟩ 12 space room _
  · intro i;dsimp only [store,offset];rw [allocate_payload]

theorem store_extension {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) :
    Extension H (store H space f room).heap := allocate_extension H _ _ _ room _

theorem store_next {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) :
    (store H space f room).heap.next=H.next+1 := allocate_next H _ _ _ room _

theorem store_words {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) :
    (store H space f room).heap.allocatedWords=H.allocatedWords+14 := allocate_words H _ _ _ room _

theorem store_cost {q : Nat} (H : Heap q) (space : 14<2^q) (f : Fields q) (room : H.next+1<2^q) :
    (store H space f room).bitOperations≤53*fee q := by
  have h:=allocate_cost H (⟨12,by omega⟩ : Word q) 12 space room (fun i=>⟨field f i,2*fee q⟩)
    (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [store]
  simp only [Nat.mul_add,Nat.add_mul] at h ⊢;omega

theorem record_space (I : Instance) (b : Nat) : 14<2^(globalWidth I b) := by
  have cap:=global_cubic_capacity I b
  have one : 1≤(N I+1)^3:=Nat.one_le_pow _ _ (by omega)
  omega

def fieldsFrom {q : Nat} (large : 12<2^q) (p : IndexPacket q) (header : Word q)
    (refs : Storage.Matrices q) (labels : Word q) (c : Component) (pad neg : Bool) : Fields q :=
  ⟨p.vertices,p.count,refs.zero,refs.one,labels,p.start,finishIndex p c.terminal,header,p.cache,
    componentWord large c,flagWord large pad,flagWord large neg⟩

def assemble (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (header : Word (globalWidth I b))
    (refs : Storage.Matrices (globalWidth I b)) (labels : Word (globalWidth I b))
    (c : Component) (pad neg : Bool) (room : H.next+1<2^(globalWidth I b)) : Action (globalWidth I b) (Word (globalWidth I b)) :=
  let p:=getIndices H (global_large I b) header
  let f:=fieldsFrom (global_large I b) p.value header refs labels c pad neg
  let result:=store H (record_space I b) f room
  ⟨result.value,result.heap,p.bitOperations+result.bitOperations+32*fee (globalWidth I b)⟩

def queryDimension (I : Instance) (b : Nat) (c : Component) (p : PreparedQuery I c) : Dimension (globalWidth I b) p.vertices.length :=
  global_dimension I b p.vertices.length (by rw [p.agrees];exact canonical_size I)

def queryRankSpace (I : Instance) (b : Nat) (c : Component) (p : PreparedQuery I c) :
    p.labels.toList.length+2<2^(globalWidth I b) := by
  simp only [Vector.length_toList]
  have d:=queryDimension I b c p
  dsimp only [Dimension] at d
  omega

/-- Representation of the complete original typed result. It is a proposition,
    not a diagnostic decoder invoked by the executable stored assembler. -/
def RepresentsQuery (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (p : PreparedQuery I c) : Prop :=
  ∃f : Fields (globalWidth I b),Node H ref (record_space I b) f ∧
    VerticesRep H (global_large I b) f.vertices p.vertices ∧ f.count.val=p.vertices.length ∧
    PairRep H ⟨f.zero,f.one⟩ (queryDimension I b c p) p.matrices ∧
    RankRep H f.labels p.labels.toList (queryRankSpace I b c p) 4 ∧
    f.start.val=p.start.val ∧ f.finish.val=p.finish.val ∧
    HeaderReady I b H f.index ∧ CacheRep I H (global_large I b) f.cache (buildCache I).value ∧
    f.component=componentWord (global_large I b) c ∧ f.padding=flagWord (global_large I b) pad ∧
    f.negative=flagWord (global_large I b) neg

theorem canonical_query (I : Instance) (c : Component) (pad neg : Bool) :
    GraphBit.queryValue I (buildCache I).value c pad neg (Bridge.vertices I) rfl=
      (queryPreparation I (buildCache I).value c pad neg).value := by
  change GraphBit.queryValue I (buildCache I).value c pad neg (Bridge.vertices I) rfl=
    GraphBit.queryValue I (buildCache I).value c pad neg (verticesWork I (buildCache I).value).value
      (vertices_work_agree I (buildCache I).value)
  exact query_value_congr I (buildCache I).value c pad neg _ _ rfl (vertices_work_agree I _) (vertices_work_agree I _).symm

end StoredPreparation
end Ohlc
