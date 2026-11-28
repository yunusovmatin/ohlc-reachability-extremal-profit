import Ohlc.CanonicalRecords
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def sourceMem (I : Instance) : sourceVertex∈Bridge.vertices I := (Bridge.vertex_mem I _).mpr (source_valid I)
def terminalMem (I : Instance) (t : Terminal) : Vertex.terminal t∈Bridge.vertices I := (Bridge.vertex_mem I _).mpr trivial

def location (I : Instance) (v : Vertex) (mem : v∈Bridge.vertices I) : Nat :=
  (Bridge.locate (Bridge.vertices I) v mem).val

theorem location_exact (I : Instance) (v : Vertex) (mem : v∈Bridge.vertices I) :
    location I v mem=(Bridge.locate (Bridge.vertices I) v mem).val := rfl

attribute [irreducible] location sourceMem terminalMem

structure IndexRun (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) where
  result : Action (globalWidth I b) (Word (globalWidth I b) × IndexPacket (globalWidth I b))
  stored : IndexNode result.heap (global_large I b) result.value.1 result.value.2
  list_eq : result.value.2.vertices=ptr
  count_eq : result.value.2.count.val=n
  start_eq : result.value.2.start.val=location I sourceVertex (sourceMem I)
  live_eq : result.value.2.live.val=location I (.terminal .live) (terminalMem I .live)
  nonloss_eq : result.value.2.nonloss.val=location I (.terminal .nonloss) (terminalMem I .nonloss)
  loss_eq : result.value.2.loss.val=location I (.terminal .loss) (terminalMem I .loss)
  cache_eq : result.value.2.cache=cache
  filtered_eq : result.value.2.filtered=filtered
  next_eq : result.heap.next=H.next+1
  words_eq : result.heap.allocatedWords=H.allocatedWords+10
  extended : Extension H result.heap
  charge : result.bitOperations≤(200*n+100)*fee (globalWidth I b)

def assembleIndices (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) (len : n=(Bridge.vertices I).length)
    (rep : VerticesRep H (global_large I b) ptr (Bridge.vertices I))
    (all : ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v) (small : n<2^(globalWidth I b))
    (s l p x : BitWork (Option Nat))
    (se : s=lookupStored H (global_large I b) n ptr sourceVertex)
    (le : l=lookupStored H (global_large I b) n ptr (.terminal .live))
    (pe : p=lookupStored H (global_large I b) n ptr (.terminal .nonloss))
    (xe : x=lookupStored H (global_large I b) n ptr (.terminal .loss))
    (room : H.next+1<2^(globalWidth I b)) : IndexRun I b H ptr n cache filtered := by
  have range : ∀(work : BitWork (Option Nat)) (v : Vertex),work=lookupStored H (global_large I b) n ptr v →
      ∀i,work.value=some i → i<2^(globalWidth I b) := by
    intro work v eq i hit
    rw [eq,len] at hit
    have a:=lookup_stored_range H (global_large I b) _ ptr rep v i hit
    omega
  let packet : IndexPacket (globalWidth I b):=⟨ptr,⟨n,small⟩,
    lookupWord s (range s _ se),lookupWord l (range l _ le),lookupWord p (range p _ pe),lookupWord x (range x _ xe),cache,filtered⟩
  let stored:=putIndices H (global_large I b) packet room
  refine ⟨⟨(stored.value,packet),stored.heap,s.bitOperations+l.bitOperations+p.bitOperations+x.bitOperations+stored.bitOperations+32*fee (globalWidth I b)⟩,
    put_indices_rep H (global_large I b) packet room,rfl,rfl,?_,?_,?_,?_,rfl,rfl,
    put_indices_next H (global_large I b) packet room,put_indices_words H (global_large I b) packet room,
    put_indices_extension H (global_large I b) packet room,?_⟩
  · exact lookup_word_exact s (range s _ se) _ (by rw [se,len,location_exact]; exact lookup_stored_exact H _ _ _ rep _ (sourceMem I))
  · exact lookup_word_exact l (range l _ le) _ (by rw [le,len,location_exact]; exact lookup_stored_exact H _ _ _ rep _ (terminalMem I .live))
  · exact lookup_word_exact p (range p _ pe) _ (by rw [pe,len,location_exact]; exact lookup_stored_exact H _ _ _ rep _ (terminalMem I .nonloss))
  · exact lookup_word_exact x (range x _ xe) _ (by rw [xe,len,location_exact]; exact lookup_stored_exact H _ _ _ rep _ (terminalMem I .loss))
  · have cost : ∀work v,work=lookupStored H (global_large I b) n ptr v → v∈Bridge.vertices I →
        work.bitOperations≤(50*n+4)*fee (globalWidth I b) := by
      intro work v eq mem
      rw [eq,len]
      exact lookup_stored_cost H _ _ _ rep v (all v mem) all (by omega)
    have a:=cost s _ se (sourceMem I)
    have d:=cost l _ le (terminalMem I .live)
    have c:=cost p _ pe (terminalMem I .nonloss)
    have e:=cost x _ xe (terminalMem I .loss)
    have st:=put_indices_cost H (global_large I b) packet room
    change s.bitOperations+l.bitOperations+p.bitOperations+x.bitOperations+(putIndices H (global_large I b) packet room).bitOperations+32*fee (globalWidth I b)≤_
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at a d c e ⊢; omega

attribute [irreducible] assembleIndices

def indexStored (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) (len : n=(Bridge.vertices I).length)
    (rep : VerticesRep H (global_large I b) ptr (Bridge.vertices I))
    (all : ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v) (small : n<2^(globalWidth I b))
    (room : H.next+1<2^(globalWidth I b)) : IndexRun I b H ptr n cache filtered :=
  let s:=lookupStored H (global_large I b) n ptr sourceVertex
  let l:=lookupStored H (global_large I b) n ptr (.terminal .live)
  let p:=lookupStored H (global_large I b) n ptr (.terminal .nonloss)
  let x:=lookupStored H (global_large I b) n ptr (.terminal .loss)
  assembleIndices I b H ptr n cache filtered len rep all small s l p x rfl rfl rfl rfl room

attribute [irreducible] indexStored

end CanonicalArena
end Ohlc
