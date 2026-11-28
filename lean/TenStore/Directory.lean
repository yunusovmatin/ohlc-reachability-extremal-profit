import TenStore.Ten
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

attribute [local irreducible] allocate

def dirOffset {q : Nat} (space : 22<2^q) (i : Fin 20) : Word q:=⟨i.val+2,by have h:=i.isLt;omega⟩
def idWord {q : Nat} (space : 22<2^q) (i : Fin 10) : Word q:=⟨i.val,by have h:=i.isLt;omega⟩
def directoryField {q : Nat} (space : 22<2^q) (refs : Ten (Word q)) (i : Fin 20) : Word q:=
 let k : Fin 10:=⟨i.val/2,by have h:=i.isLt;omega⟩
 if i.val%2=0 then idWord space k else get refs k

structure DirectoryRep {q : Nat} (H : Heap q) (space : 22<2^q) (ref : Word q) (refs : Ten (Word q)) : Prop where
 live : ref.val<H.next
 tag : (H.memory ref (zeroWord q)).val=12
 length : (H.memory ref ⟨1,by omega⟩).val=20
 contents : ∀i,H.memory ref (dirOffset space i)=directoryField space refs i

def ValidDirectory {q : Nat} (H : Heap q) (space : 22<2^q) (ref : Word q) : Prop:=∃refs,DirectoryRep H space ref refs

def storeDirectory {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : Action q (Word q):=
 let a:=allocate H ⟨12,by omega⟩ 20 space room (fun i=>⟨directoryField space refs i,18*fee q⟩)
 ⟨a.value,a.heap,a.bitOperations+16*fee q⟩

theorem directory_rep {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : DirectoryRep (storeDirectory H space refs room).heap space (storeDirectory H space refs room).value refs := by
 refine ⟨?_,?_,?_,?_⟩
 · rw [storeDirectory.eq_def];dsimp only;rw [allocate_id,allocate_next];omega
 · exact congrArg Fin.val (allocate_tag H (⟨12,by omega⟩ : Word q) 20 space room (fun i=>⟨directoryField space refs i,18*fee q⟩))
 · exact allocate_length H _ _ space room _
 · intro i;exact allocate_payload H _ _ space room _ i

theorem directory_extension {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : Extension H (storeDirectory H space refs room).heap:=allocate_extension H _ _ space room _

theorem directory_next {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : (storeDirectory H space refs room).heap.next=H.next+1:=allocate_next H _ _ space room _

theorem directory_words {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : (storeDirectory H space refs room).heap.allocatedWords=H.allocatedWords+22:=allocate_words H _ _ space room _

theorem directory_cost {q : Nat} (H : Heap q) (space : 22<2^q) (refs : Ten (Word q))
 (room : H.next+1<2^q) : (storeDirectory H space refs room).bitOperations≤512*fee q := by
 have h:=allocate_cost H ⟨12,by omega⟩ 20 space room (fun i=>(⟨directoryField space refs i,18*fee q⟩ : BitWork (Word q)))
  (18*fee q) (fun _=>Nat.le_refl _)
 change _+16*fee q≤_
 omega

theorem directory_even {q : Nat} (space : 22<2^q) (refs : Ten (Word q)) (i : Fin 10) :
 directoryField space refs ⟨2*i.val,by have h:=i.isLt;omega⟩=idWord space i := by
 dsimp only [directoryField]
 rw [if_pos (show (2*i.val)%2=0 by omega)]
 apply Fin.ext;change (2*i.val)/2=i.val;omega

theorem directory_odd {q : Nat} (space : 22<2^q) (refs : Ten (Word q)) (i : Fin 10) :
 directoryField space refs ⟨2*i.val+1,by have h:=i.isLt;omega⟩=get refs i := by
 dsimp only [directoryField]
 rw [if_neg (show ¬(2*i.val+1)%2=0 by omega)]
 apply congrArg (get refs)
 apply Fin.ext;change (2*i.val+1)/2=i.val;omega

def readEntry {q : Nat} (H : Heap q) (space : 22<2^q) (ref : Word q) (i : Fin 10)
 (valid : ValidDirectory H space ref) : BitWork (Fin 10×Word q):=
 let a:=readWord H ref (dirOffset space ⟨2*i.val,by have h:=i.isLt;omega⟩)
 let b:=readWord H ref (dirOffset space ⟨2*i.val+1,by have h:=i.isLt;omega⟩)
 let small : a.value.val<10:=by
  obtain ⟨refs,node⟩:=valid
  have eq:=node.contents ⟨2*i.val,by have h:=i.isLt;omega⟩
  rw [directory_even] at eq
  change (H.memory ref _).val<10
  rw [eq];exact i.isLt
 ⟨(⟨a.value.val,small⟩,b.value),a.bitOperations+b.bitOperations+8*fee q⟩

theorem read_entry_exact {q : Nat} (H : Heap q) (space : 22<2^q) (ref : Word q) (i : Fin 10)
 (valid : ValidDirectory H space ref) (refs : Ten (Word q)) (rep : DirectoryRep H space ref refs) :
 (readEntry H space ref i valid).value=(i,get refs i) := by
 have a:=rep.contents ⟨2*i.val,by have h:=i.isLt;omega⟩
 have b:=rep.contents ⟨2*i.val+1,by have h:=i.isLt;omega⟩
 rw [directory_even] at a;rw [directory_odd] at b
 apply Prod.ext
 · apply Fin.ext
   change (H.memory ref _).val=i.val
   rw [a];rfl
 · change H.memory ref _=get refs i
   exact b

theorem read_entry_cost {q : Nat} (H : Heap q) (space : 22<2^q) (ref : Word q) (i : Fin 10)
 (valid : ValidDirectory H space ref) : (readEntry H space ref i valid).bitOperations=10*fee q := by
 dsimp only [readEntry,readWord];omega

def routeScalar {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (i : Fin 10) (valid : ValidDirectory H space ref) : BitWork Weight:=
 let e:=readEntry H space ref i valid
 let read:=readScalar (get heaps e.value.1) large e.value.2
 ⟨read.value,e.bitOperations+read.bitOperations+16*fee q⟩

theorem route_scalar_value {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (i : Fin 10) (valid : ValidDirectory H space ref) (refs : Ten (Word q))
 (node : DirectoryRep H space ref refs) (w : Weight) (rep : ScalarRep (get heaps i) large (get refs i) w) :
 (routeScalar heaps H large space ref i valid).value=w := by
 dsimp only [routeScalar]
 rw [read_entry_exact H space ref i valid refs node]
 exact read_scalar_value (get heaps i) large (get refs i) w rep

theorem route_scalar_cost {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (i : Fin 10) (valid : ValidDirectory H space ref) :
 (routeScalar heaps H large space ref i valid).bitOperations=40*fee q := by
 dsimp only [routeScalar]
 rw [read_entry_cost,read_scalar_cost];omega
end Ohlc.TenStore
