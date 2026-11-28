import TenStore.Aggregate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore PowerStore

attribute [local irreducible] storeResults

def assemble {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) : Action q (Word q):=
 let loaded:=loadTen heaps H large space ref valid
 let result:=aggregate q loaded.value
 let stored:=storeResults H large result.value (aggregate_fits loaded.value safe) room
 ⟨stored.value,stored.heap,loaded.bitOperations+result.bitOperations+stored.bitOperations+32*fee q⟩

theorem assemble_rep {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) (refs : Ten (Word q)) (node : DirectoryRep H space ref refs)
 (v : Ten Weight) (rep : ∀i,ScalarRep (get heaps i) large (get refs i) (get v i)) :
 ResultsRep (assemble heaps H large space ref valid safe room).heap large
  (assemble heaps H large space ref valid safe room).value (assembledValue v) := by
 let loaded:=loadTen heaps H large space ref valid
 let stats:=aggregate q loaded.value
 let stored:=storeResults H large stats.value (aggregate_fits loaded.value safe) room
 have sr : ResultsRep stored.heap large stored.value stats.value:=store_results_rep H large stats.value (aggregate_fits loaded.value safe) room
 have lv : loaded.value=v:=load_ten_value heaps H large space ref valid refs node v rep
 have sv : stats.value=assembledValue v:=by rw [aggregate_value,lv]
 rw [sv] at sr
 rw [assemble.eq_def]
 exact sr

theorem assemble_extension {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) : Extension H (assemble heaps H large space ref valid safe room).heap:=
 store_results_extension H large _ _ room

theorem assemble_next {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) : (assemble heaps H large space ref valid safe room).heap.next=H.next+1:=
 store_results_next H large _ _ room

theorem assemble_words {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) : (assemble heaps H large space ref valid safe room).heap.allocatedWords=H.allocatedWords+11:=
 store_results_words H large _ _ room

theorem assemble_cost {q : Nat} (heaps : Ten (Heap q)) (H : Heap q) (large : 12<2^q) (space : 22<2^q)
 (ref : Word q) (valid : ValidDirectory H space ref)
 (safe : ∀i,Fits q (get (loadTen heaps H large space ref valid).value i))
 (room : H.next+1<2^q) : (assemble heaps H large space ref valid safe room).bitOperations≤2048*fee q := by
 have loaded:=load_ten_cost heaps H large space ref valid
 have ag:=aggregate_cost large (loadTen heaps H large space ref valid).value safe
 have store:=store_results_cost H large (aggregate q (loadTen heaps H large space ref valid).value).value
  (aggregate_fits _ safe) room
 rw [assemble.eq_def]
 dsimp only
 omega
end Ohlc.TenStore
