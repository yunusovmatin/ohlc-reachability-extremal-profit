import Ohlc.CanonicalLookup
set_option autoImplicit false
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

structure IndexPacket (q : Nat) where
  vertices : Word q
  count : Word q
  start : Word q
  live : Word q
  nonloss : Word q
  loss : Word q
  cache : Word q
  filtered : Word q

def indexField {q : Nat} (p : IndexPacket q) (i : Fin 8) : Word q :=
  match i.val with
  | 0=>p.vertices | 1=>p.count | 2=>p.start | 3=>p.live | 4=>p.nonloss | 5=>p.loss
  | 6=>p.cache | _=>p.filtered

def indexOffset {q : Nat} (large : 12<2^q) (i : Fin 8) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩

structure IndexNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : IndexPacket q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=11
  length : (H.memory ptr ⟨1,by omega⟩).val=8
  fields : ∀i : Fin 8,H.memory ptr (indexOffset large i)=indexField p i

def putIndices {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨11,by omega⟩ 8 (by omega) room (fun i=>⟨indexField p i,2*fee q⟩)

theorem put_indices_next {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : (putIndices H large p room).heap.next=H.next+1 := allocate_next _ _ _ _ _ _

theorem put_indices_words {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : (putIndices H large p room).heap.allocatedWords=H.allocatedWords+10 := by
  dsimp only [putIndices]; rw [allocate_words]

theorem put_indices_extension {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : Extension H (putIndices H large p room).heap := allocate_extension _ _ _ _ _ _

theorem put_indices_rep {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : IndexNode (putIndices H large p room).heap large (putIndices H large p room).value p := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [putIndices]; rw [allocate_id,allocate_next]; omega
  · dsimp only [putIndices]; rw [allocate_tag]
  · dsimp only [putIndices]; rw [allocate_length]
  · intro i; dsimp only [putIndices,indexOffset]; rw [allocate_payload]

theorem put_indices_cost {q : Nat} (H : Heap q) (large : 12<2^q) (p : IndexPacket q)
    (room : H.next+1<2^q) : (putIndices H large p room).bitOperations≤37*fee q := by
  have c:=allocate_cost H (⟨11,by omega⟩ : Word q) 8 (by omega) room (fun i=>⟨indexField p i,2*fee q⟩)
    (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [putIndices]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at c ⊢; omega

def getIndices {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (IndexPacket q) :=
  let a:=readWord H ptr (indexOffset large 0)
  let b:=readWord H ptr (indexOffset large 1)
  let c:=readWord H ptr (indexOffset large 2)
  let d:=readWord H ptr (indexOffset large 3)
  let e:=readWord H ptr (indexOffset large 4)
  let f:=readWord H ptr (indexOffset large 5)
  let g:=readWord H ptr (indexOffset large 6)
  let h:=readWord H ptr (indexOffset large 7)
  ⟨⟨a.value,b.value,c.value,d.value,e.value,f.value,g.value,h.value⟩,
    a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+g.bitOperations+h.bitOperations+16*fee q⟩

theorem get_indices_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : IndexPacket q)
    (rep : IndexNode H large ptr p) : (getIndices H large ptr).value=p := by
  have a:=rep.fields 0; have b:=rep.fields 1; have c:=rep.fields 2; have d:=rep.fields 3
  have e:=rep.fields 4; have f:=rep.fields 5; have g:=rep.fields 6; have h:=rep.fields 7
  dsimp only [getIndices,readWord]; rw [a,b,c,d,e,f,g,h]; cases p; rfl

theorem get_indices_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getIndices H large ptr).bitOperations=24*fee q := by dsimp only [getIndices,readWord]; omega

/-- Conversion is executed only after a charged stored lookup; failure uses zero,
    and the source/terminal membership proofs below show that it never occurs. -/
def lookupWord {q : Nat} (work : BitWork (Option Nat)) (range : ∀i,work.value=some i → i<2^q) : Word q :=
  ⟨work.value.getD 0,by cases eq:work.value with
    | none=>simp [eq]; exact Nat.two_pow_pos q
    | some i=>simpa [eq] using range i eq⟩

theorem lookup_word_exact {q : Nat} (work : BitWork (Option Nat)) (range : ∀i,work.value=some i → i<2^q)
    (i : Nat) (eq : work.value=some i) : (lookupWord work range).val=i := by simp [lookupWord,eq]

end CanonicalArena
end Ohlc

