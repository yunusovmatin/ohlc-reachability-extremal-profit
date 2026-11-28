import TenStore.Primitives
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

structure ResultFits (q : Nat) (r : Scatter.Results) : Prop where
 markedLo : Fits q r.markedLo
 markedHi : Fits q r.markedHi
 quotaLo : Fits q r.quotaLo
 quotaHi : Fits q r.quotaHi

structure ResultPacket (q : Nat) where
 markedLo : Wire q
 markedHi : Wire q
 quotaLo : Wire q
 quotaHi : Wire q
 empty : Word q

def packetValue {q : Nat} (p : ResultPacket q) : Scatter.Results:=
 ⟨decodeWire p.markedLo,decodeWire p.markedHi,decodeWire p.quotaLo,decodeWire p.quotaHi,decide (p.empty.val=1)⟩

def packetField {q : Nat} (p : ResultPacket q) (i : Fin 9) : Word q:=
 match i.val with | 0=>p.markedLo.tag | 1=>p.markedLo.payload | 2=>p.markedHi.tag | 3=>p.markedHi.payload | 4=>p.quotaLo.tag | 5=>p.quotaLo.payload | 6=>p.quotaHi.tag | 7=>p.quotaHi.payload | _=>p.empty

def resultOffset {q : Nat} (large : 12<2^q) (i : Fin 9) : Word q:=⟨i.val+2,by have h:=i.isLt;omega⟩

def packResult {q : Nat} (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r) : BitWork (ResultPacket q):=
 let a:=encoded large (⟨r.markedLo,2*fee q⟩ : BitWork Weight) fits.markedLo
 let b:=encoded large (⟨r.markedHi,2*fee q⟩ : BitWork Weight) fits.markedHi
 let c:=encoded large (⟨r.quotaLo,2*fee q⟩ : BitWork Weight) fits.quotaLo
 let d:=encoded large (⟨r.quotaHi,2*fee q⟩ : BitWork Weight) fits.quotaHi
 ⟨⟨a.value,b.value,c.value,d.value,⟨if r.quotaEmpty then 1 else 0,by split <;> omega⟩⟩,
  a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+16*fee q⟩

theorem pack_result_value {q : Nat} (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r) :
 packetValue (packResult large r fits).value=r := by
 cases r with
 | mk a b c d e=>
  simp only [packResult,packetValue,encoded_value]
  cases e <;> rfl

theorem pack_result_cost {q : Nat} (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r) :
 (packResult large r fits).bitOperations=48*fee q := by
 change (2*fee q+6*fee q)+(2*fee q+6*fee q)+(2*fee q+6*fee q)+(2*fee q+6*fee q)+16*fee q=_
 omega

structure ResultNode {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (p : ResultPacket q) : Prop where
 live : ref.val<H.next
 tag : (H.memory ref (zeroWord q)).val=12
 length : (H.memory ref ⟨1,by omega⟩).val=9
 contents : ∀i,H.memory ref (resultOffset large i)=packetField p i

def ResultsRep {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (r : Scatter.Results) : Prop:=
 ∃p,ResultNode H large ref p ∧ packetValue p=r

attribute [local irreducible] allocate

def storeResults {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : Action q (Word q):=
 let p:=packResult large r fits
 let a:=allocate H ⟨12,large⟩ 9 (by omega) room (fun i=>⟨packetField p.value i,16*fee q⟩)
 ⟨a.value,a.heap,p.bitOperations+a.bitOperations+16*fee q⟩

theorem store_results_rep {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : ResultsRep (storeResults H large r fits room).heap large (storeResults H large r fits room).value r := by
 refine ⟨(packResult large r fits).value,?_,pack_result_value large r fits⟩
 refine ⟨?_,?_,?_,?_⟩
 · rw [storeResults.eq_def];dsimp only;rw [allocate_id,allocate_next];omega
 · exact congrArg Fin.val (allocate_tag H (⟨12,large⟩ : Word q) 9 (by omega) room (fun i=>⟨packetField (packResult large r fits).value i,16*fee q⟩))
 · exact allocate_length H _ _ _ room _
 · intro i;exact allocate_payload H _ _ _ room _ i

theorem store_results_extension {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : Extension H (storeResults H large r fits room).heap:=allocate_extension H _ _ _ room _

theorem store_results_next {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : (storeResults H large r fits room).heap.next=H.next+1:=allocate_next H _ _ _ room _

theorem store_results_words {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : (storeResults H large r fits room).heap.allocatedWords=H.allocatedWords+11:=allocate_words H _ _ _ room _

theorem store_results_cost {q : Nat} (H : Heap q) (large : 12<2^q) (r : Scatter.Results) (fits : ResultFits q r)
 (room : H.next+1<2^q) : (storeResults H large r fits room).bitOperations≤256*fee q := by
 have cost:=allocate_cost H (⟨12,large⟩ : Word q) 9 (by omega) room
  (fun i=>(⟨packetField (packResult large r fits).value i,16*fee q⟩ : BitWork (Word q))) (16*fee q) (fun _=>Nat.le_refl _)
 rw [storeResults.eq_def];dsimp only
 rw [pack_result_cost]
 omega
end Ohlc.TenStore
