import CanonicalProducer.Dedup
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.CanonicalProducer
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena
def lookupAt {q : Nat} (w : Nat) (width : w=q) :
    Heap q → 12<2^q → Nat → Word q → Vertex → BitWork (Option Nat) :=
  RawFilter.atWidth w width (fun k => @lookupStored k)

def putIndicesAt {q : Nat} (w : Nat) (width : w=q) :
    (H : Heap q) → 12<2^q → IndexPacket q → H.next+1<2^q → Action q (Word q) :=
  RawFilter.atWidth w width (fun k => @putIndices k)

theorem lookup_at_exact {q : Nat} (w : Nat) (width : w=q) :
    lookupAt w width=lookupStored (q:=q) := by
  subst w
  rfl

theorem put_indices_at_exact {q : Nat} (w : Nat) (width : w=q) :
    putIndicesAt w width=putIndices (q:=q) := by
  subst w
  rfl


def assembleIndicesAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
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
  let stored:=putIndicesAt w width H (global_large I b) packet room
  have stored_eq : stored=putIndices H (global_large I b) packet room := by
    exact congrArg (fun f => f H (global_large I b) packet room) (put_indices_at_exact w width)
  refine ⟨⟨(stored.value,packet),stored.heap,s.bitOperations+l.bitOperations+p.bitOperations+x.bitOperations+stored.bitOperations+32*fee w⟩,
    by rw [stored_eq]; exact put_indices_rep H (global_large I b) packet room,rfl,rfl,?_,?_,?_,?_,rfl,rfl,
    by rw [stored_eq]; exact put_indices_next H (global_large I b) packet room,
    by rw [stored_eq]; exact put_indices_words H (global_large I b) packet room,
    by rw [stored_eq]; exact put_indices_extension H (global_large I b) packet room,?_⟩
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
    change s.bitOperations+l.bitOperations+p.bitOperations+x.bitOperations+stored.bitOperations+32*fee w≤_
    rw [stored_eq,congrArg fee width]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at a d c e ⊢; omega

def indexAt (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) (len : n=(Bridge.vertices I).length)
    (rep : VerticesRep H (global_large I b) ptr (Bridge.vertices I))
    (all : ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v) (small : n<2^(globalWidth I b))
    (room : H.next+1<2^(globalWidth I b)) : IndexRun I b H ptr n cache filtered :=
  let s:=lookupAt w width H (global_large I b) n ptr sourceVertex
  let l:=lookupAt w width H (global_large I b) n ptr (.terminal .live)
  let p:=lookupAt w width H (global_large I b) n ptr (.terminal .nonloss)
  let x:=lookupAt w width H (global_large I b) n ptr (.terminal .loss)
  assembleIndicesAt I b w width H ptr n cache filtered len rep all small s l p x
    (congrArg (fun f => f H (global_large I b) n ptr sourceVertex) (lookup_at_exact w width))
    (congrArg (fun f => f H (global_large I b) n ptr (.terminal .live)) (lookup_at_exact w width))
    (congrArg (fun f => f H (global_large I b) n ptr (.terminal .nonloss)) (lookup_at_exact w width))
    (congrArg (fun f => f H (global_large I b) n ptr (.terminal .loss)) (lookup_at_exact w width)) room

theorem assemble_indices_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) (len : n=(Bridge.vertices I).length)
    (rep : VerticesRep H (global_large I b) ptr (Bridge.vertices I))
    (all : ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v) (small : n<2^(globalWidth I b))
    (s l p x : BitWork (Option Nat))
    (se : s=lookupStored H (global_large I b) n ptr sourceVertex)
    (le : l=lookupStored H (global_large I b) n ptr (.terminal .live))
    (pe : p=lookupStored H (global_large I b) n ptr (.terminal .nonloss))
    (xe : x=lookupStored H (global_large I b) n ptr (.terminal .loss))
    (room : H.next+1<2^(globalWidth I b)) : 
    assembleIndicesAt I b w width H ptr n cache filtered len rep all small s l p x se le pe xe room=
      assembleIndices I b H ptr n cache filtered len rep all small s l p x se le pe xe room := by
  subst w
  unfold assembleIndicesAt assembleIndices putIndicesAt RawFilter.atWidth
  rfl


theorem index_at_exact (I : Instance) (b w : Nat) (width : w=globalWidth I b) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) (n : Nat)
    (cache filtered : Word (globalWidth I b)) (len : n=(Bridge.vertices I).length)
    (rep : VerticesRep H (global_large I b) ptr (Bridge.vertices I))
    (all : ∀v∈Bridge.vertices I,VertexFits (globalWidth I b) v) (small : n<2^(globalWidth I b))
    (room : H.next+1<2^(globalWidth I b)) : 
    indexAt I b w width H ptr n cache filtered len rep all small room=
      indexStored I b H ptr n cache filtered len rep all small room := by
  subst w
  unfold indexAt indexStored
  simp only [assemble_indices_at_exact,lookup_at_exact]

end Ohlc.CanonicalProducer
