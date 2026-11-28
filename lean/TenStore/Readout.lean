import TenStore.Packet
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore PowerStore

def readPacket {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) : BitWork (ResultPacket q):=
 let a:=readWord H ref (resultOffset large 0)
 let b:=readWord H ref (resultOffset large 1)
 let c:=readWord H ref (resultOffset large 2)
 let d:=readWord H ref (resultOffset large 3)
 let e:=readWord H ref (resultOffset large 4)
 let f:=readWord H ref (resultOffset large 5)
 let g:=readWord H ref (resultOffset large 6)
 let h:=readWord H ref (resultOffset large 7)
 let i:=readWord H ref (resultOffset large 8)
 ⟨⟨⟨a.value,b.value⟩,⟨c.value,d.value⟩,⟨e.value,f.value⟩,⟨g.value,h.value⟩,i.value⟩,
  a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+e.bitOperations+f.bitOperations+
   g.bitOperations+h.bitOperations+i.bitOperations+32*fee q⟩

theorem read_packet_exact {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (p : ResultPacket q)
 (rep : ResultNode H large ref p) : (readPacket H large ref).value=p := by
 have a:=rep.contents 0;have b:=rep.contents 1;have c:=rep.contents 2;have d:=rep.contents 3
 have e:=rep.contents 4;have f:=rep.contents 5;have g:=rep.contents 6;have h:=rep.contents 7;have i:=rep.contents 8
 dsimp only [readPacket,readWord]
 rw [a,b,c,d,e,f,g,h,i]
 cases p;rfl

theorem read_packet_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) :
 (readPacket H large ref).bitOperations=41*fee q := by dsimp only [readPacket,readWord];omega

def readResults {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) : BitWork Scatter.Results:=
 let p:=readPacket H large ref
 ⟨packetValue p.value,p.bitOperations+32*fee q⟩

theorem read_results_value {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) (r : Scatter.Results)
 (rep : ResultsRep H large ref r) : (readResults H large ref).value=r := by
 obtain ⟨p,node,value⟩:=rep
 dsimp only [readResults]
 rw [read_packet_exact H large ref p node]
 exact value

theorem read_results_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ref : Word q) :
 (readResults H large ref).bitOperations=73*fee q := by dsimp only [readResults];rw [read_packet_cost];omega
end Ohlc.TenStore
