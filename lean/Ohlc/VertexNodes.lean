import Ohlc.CacheReification

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def vertexTag : Vertex → Nat
  | .boundary _ .waiting => 0 | .boundary _ (.active _) => 1
  | .postLoss _ false => 2 | .postLoss _ true => 3
  | .terminal .live => 4 | .terminal .nonloss => 5 | .terminal .loss => 6

def vertexIndex : Vertex → Nat
  | .boundary i _ | .postLoss i _ => i | .terminal _ => 0

def vertexPeak : Vertex → Int | .boundary _ (.active h) => h | _ => 0

def VertexFits (q : Nat) (v : Vertex) : Prop := vertexIndex v<2^q ∧ Fits q (.finite (vertexPeak v))

structure VertexPacket (q : Nat) where
  tag : Word q
  index : Word q
  peak : Wire q

/-- Tags distinguish waiting/active, both post-loss flags and all terminals. -/
def encodeVertex {q : Nat} (large : 12<2^q) (v : Vertex) (fit : VertexFits q v) : BitWork (VertexPacket q) :=
  let peak:=encodeIntegerBits (by omega) (vertexPeak v) fit.2
  ⟨⟨⟨vertexTag v,by cases v with
      | boundary i l => cases l <;> dsimp only [vertexTag] <;> omega
      | postLoss i z => cases z <;> dsimp only [vertexTag] <;> omega
      | terminal t => cases t <;> dsimp only [vertexTag] <;> omega⟩,⟨vertexIndex v,fit.1⟩,peak.value⟩,
    peak.bitOperations+8*fee q⟩

def decodeVertex {q : Nat} (p : VertexPacket q) : Vertex :=
  match p.tag.val with
  | 0 => .boundary p.index.val .waiting
  | 1 => .boundary p.index.val (.active (finiteDecode p.peak))
  | 2 => .postLoss p.index.val false | 3 => .postLoss p.index.val true
  | 4 => .terminal .live | 5 => .terminal .nonloss | _ => .terminal .loss

theorem decode_encode_vertex {q : Nat} (large : 12<2^q) (v : Vertex) (fit : VertexFits q v) :
    decodeVertex (encodeVertex large v fit).value=v := by
  cases v with
  | boundary i l => cases l <;> simp [decodeVertex,encodeVertex,vertexTag,vertexIndex,vertexPeak,encodeIntegerBits,finite_decode_encode]
  | postLoss i z => cases z <;> rfl
  | terminal t => cases t <;> rfl

def vertexOffset {q : Nat} (large : 12<2^q) (i : Fin 5) : Word q := ⟨i.val+2,by have h:=i.isLt; omega⟩
def vertexField {q : Nat} (p : VertexPacket q) (tail : Word q) (i : Fin 5) : Word q :=
  match i.val with | 0=>p.tag | 1=>p.index | 2=>p.peak.tag | 3=>p.peak.payload | _=>tail

structure VertexNode {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (p : VertexPacket q) (tail : Word q) : Prop where
  live : ptr.val<H.next
  tag : (H.memory ptr (zeroWord q)).val=10
  length : (H.memory ptr ⟨1,by omega⟩).val=5
  fields : ∀i : Fin 5,H.memory ptr (vertexOffset large i)=vertexField p tail i

def putVertex {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : Action q (Word q) :=
  let encoded:=encodeVertex large v fit
  let obj:=allocate H ⟨10,by omega⟩ 5 (by omega) room (fun i=>⟨vertexField encoded.value tail i,2*fee q⟩)
  ⟨obj.value,obj.heap,encoded.bitOperations+obj.bitOperations+4*fee q⟩

theorem put_vertex_next {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : (putVertex H large v fit tail room).heap.next=H.next+1 := by
  dsimp only [putVertex]; rw [allocate_next]

theorem put_vertex_words {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : (putVertex H large v fit tail room).heap.allocatedWords=H.allocatedWords+7 := by
  dsimp only [putVertex]; rw [allocate_words]

theorem put_vertex_extension {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : Extension H (putVertex H large v fit tail room).heap := by
  dsimp only [putVertex]
  exact allocate_extension H ⟨10,by omega⟩ 5 (by omega) room
    (fun i=>⟨vertexField (encodeVertex large v fit).value tail i,2*fee q⟩)

theorem put_vertex_rep {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) :
    VertexNode (putVertex H large v fit tail room).heap large (putVertex H large v fit tail room).value
      (encodeVertex large v fit).value tail := by
  dsimp only [putVertex]
  refine ⟨?_,?_,?_,?_⟩
  · rw [allocate_id,allocate_next]; omega
  · rw [allocate_tag]
  · rw [allocate_length]
  · intro i; dsimp only [vertexOffset]; rw [allocate_payload]

theorem put_vertex_cost {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fit : VertexFits q v)
    (tail : Word q) (room : H.next+1<2^q) : (putVertex H large v fit tail room).bitOperations≤48*fee q := by
  have a:=allocate_cost H ⟨10,by omega⟩ 5 (by omega) room
    (fun i=>⟨vertexField (encodeVertex large v fit).value tail i,2*fee q⟩) (2*fee q) (fun _=>Nat.le_refl _)
  dsimp only [putVertex,encodeVertex,encodeIntegerBits]
  dsimp only [encodeVertex,encodeIntegerBits] at a
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at a ⊢; omega

def getVertex {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) : BitWork (Vertex × Word q) :=
  let a:=readWord H ptr (vertexOffset large 0)
  let b:=readWord H ptr (vertexOffset large 1)
  let c:=readWord H ptr (vertexOffset large 2)
  let d:=readWord H ptr (vertexOffset large 3)
  let tail:=readWord H ptr (vertexOffset large 4)
  ⟨(decodeVertex ⟨a.value,b.value,⟨c.value,d.value⟩⟩,tail.value),
    a.bitOperations+b.bitOperations+c.bitOperations+d.bitOperations+tail.bitOperations+12*fee q⟩

theorem get_vertex_value {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (p : VertexPacket q) (tail : Word q) (rep : VertexNode H large ptr p tail) :
    (getVertex H large ptr).value=(decodeVertex p,tail) := by
  have a:=rep.fields 0; have b:=rep.fields 1; have c:=rep.fields 2; have d:=rep.fields 3; have e:=rep.fields 4
  dsimp only [getVertex,readWord]; rw [a,b,c,d,e]; cases p; rfl

theorem get_vertex_cost {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) :
    (getVertex H large ptr).bitOperations=17*fee q := by dsimp only [getVertex,readWord]; omega

theorem vertex_node_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (p : VertexPacket q) (tail : Word q) (rep : VertexNode H large ptr p tail) :
    VertexNode J large ptr p tail :=
  ⟨Nat.lt_of_lt_of_le rep.live ext.next,by rw [ext.frame ptr rep.live]; exact rep.tag,
    by rw [ext.frame ptr rep.live]; exact rep.length,
    fun i=>(ext.frame ptr rep.live _).trans (rep.fields i)⟩

inductive VerticesRep {q : Nat} (H : Heap q) (large : 12<2^q) : Word q → List Vertex → Prop
  | nil : VerticesRep H large (zeroWord q) []
  | cons (ptr tail : Word q) (p : VertexPacket q) (v : Vertex) (vs : List Vertex)
      (node : VertexNode H large ptr p tail) (decode : decodeVertex p=v)
      (rest : VerticesRep H large tail vs) : VerticesRep H large ptr (v::vs)

theorem vertices_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (vs : List Vertex) (rep : VerticesRep H large ptr vs) : VerticesRep J large ptr vs := by
  induction rep with
  | nil => exact .nil
  | cons ptr tail p v vs node dec rest ih =>
    exact .cons ptr tail p v vs (vertex_node_extension ext large ptr p tail node) dec ih

theorem vertices_head {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (v : Vertex) (vs : List Vertex)
    (rep : VerticesRep H large ptr (v::vs)) :
    (getVertex H large ptr).value.1=v ∧ VerticesRep H large (getVertex H large ptr).value.2 vs := by
  cases rep with
  | cons ptr tail packet _ _ node dec rest =>
    rw [get_vertex_value H large ptr packet tail node,dec]; exact ⟨rfl,rest⟩

end VertexArena
end Ohlc
