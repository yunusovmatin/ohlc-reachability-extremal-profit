import TenStore.Semantics
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

attribute [local irreducible] putRef

def ScalarRep {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (value : Weight) : Prop:=
 ∃w : Wire q,RefNode H large ref w.tag w.payload ∧ decodeWire w=value

def storeScalar {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : Action q (Word q):=
 let w:=encodeWeight q (by omega) value fit
 let out:=putRef H large w.tag w.payload room
 ⟨out.value,out.heap,out.bitOperations+8*fee q⟩

theorem store_scalar_rep {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : ScalarRep (storeScalar H large value fit room).heap large (storeScalar H large value fit room).value value:=
 ⟨encodeWeight q (by omega) value fit,put_ref_node H large _ _ room,decode_encode_weight q (by omega) value fit⟩

theorem scalar_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q) (ref : Word q) (w : Weight)
 (rep : ScalarRep H large ref w) : ScalarRep J large ref w := by
 obtain ⟨v,node,eq⟩:=rep
 exact ⟨v,ref_node_extension ext large ref v.tag v.payload node,eq⟩

theorem scalar_live {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (w : Weight)
 (rep : ScalarRep H large ref w) : ref.val<H.next := by obtain ⟨v,node,eq⟩:=rep;exact node.live

theorem store_scalar_extension {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : Extension H (storeScalar H large value fit room).heap:=put_ref_extension H large _ _ room

theorem store_scalar_next {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : (storeScalar H large value fit room).heap.next=H.next+1:=put_ref_next H large _ _ room

theorem store_scalar_words {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : (storeScalar H large value fit room).heap.allocatedWords=H.allocatedWords+4:=put_ref_words H large _ _ room

theorem store_scalar_cost {q : Nat} (H : Heap q) (large : 12<2^q) (value : Weight) (fit : Fits q value)
 (room : H.next+1<2^q) : (storeScalar H large value fit room).bitOperations≤24*fee q := by
 have h:=put_ref_cost H large (encodeWeight q (by omega) value fit).tag (encodeWeight q (by omega) value fit).payload room
 change _+8*fee q≤_;omega

def readScalar {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) : BitWork Weight:=
 let pair:=getRef H large ref
 ⟨decodeWire ⟨pair.value.1,pair.value.2⟩,pair.bitOperations+8*fee q⟩

theorem read_scalar_value {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (value : Weight)
 (rep : ScalarRep H large ref value) : (readScalar H large ref).value=value := by
 obtain ⟨w,node,eq⟩:=rep
 dsimp only [readScalar]
 rw [get_ref_exact H large ref w.tag w.payload node]
 exact eq

theorem read_scalar_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) :
 (readScalar H large ref).bitOperations=14*fee q := by dsimp only [readScalar];rw [get_ref_cost];omega
end Ohlc.TenStore
