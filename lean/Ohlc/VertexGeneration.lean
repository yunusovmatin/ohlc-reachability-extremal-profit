import Ohlc.VertexValidity

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

structure VStage {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex) (tail : Word q) (budget : Nat) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+xs.length
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*xs.length
  extended : Extension H result.heap
  represented : ∀zs,VerticesRep H large tail zs → VerticesRep result.heap large result.value (xs++zs)
  charge : result.bitOperations≤budget*fee q

def emptyVertices {q : Nat} (H : Heap q) (large : 12<2^q) (tail : Word q) : VStage H large [] tail 4 :=
  ⟨⟨tail,H,4*fee q⟩,by simp,by simp,extension_refl H,fun _ rep=>rep,Nat.le_refl _⟩

def prependVertex {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (tail : Word q) (budget : Nat) (old : VStage H large xs tail budget)
    (v : Vertex) (fit : VertexFits q v) (room : old.result.heap.next+1<2^q) : VStage H large (v::xs) tail (budget+54) :=
  let head:=putVertex old.result.heap large v fit old.result.value room
  ⟨⟨head.value,head.heap,old.result.bitOperations+head.bitOperations+6*fee q⟩,
    by rw [put_vertex_next,old.next_eq]; simp only [List.length_cons]; omega,
    by rw [put_vertex_words,old.words_eq]; simp only [List.length_cons,Nat.mul_add]; omega,
    by
      exact @extension_trans q H old.result.heap head.heap old.extended
        (put_vertex_extension old.result.heap large v fit old.result.value room),
    by
      intro zs rep
      apply VerticesRep.cons
      · exact put_vertex_rep old.result.heap large v fit old.result.value room
      · exact decode_encode_vertex large v fit
      · exact vertices_rep_extension (put_vertex_extension old.result.heap large v fit old.result.value room)
          large old.result.value (xs++zs) (old.represented zs rep),
    by have a:=old.charge; have b:=put_vertex_cost old.result.heap large v fit old.result.value room
       dsimp only [head]; simp only [Nat.add_mul] at *; omega⟩

attribute [irreducible] prependVertex

structure ActiveStage {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n i : Nat) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+n
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*n
  extended : Extension H result.heap
  represented : ∀xs,PricesRep H large source xs → xs.length=n → ∀zs,VerticesRep H large tail zs →
    VerticesRep result.heap large result.value (xs.map (fun h=>Vertex.boundary i (.active h))++zs)
  charge : result.bitOperations≤(70*n+4)*fee q

def assembleActive {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n i : Nat) (tailPtr : Word q)
    (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (tail : ActiveStage H large read.value.2 n i tailPtr)
    (node : VStage tail.result.heap large [Vertex.boundary i (.active read.value.1)] tail.result.value 58) :
    ActiveStage H large ptr (n+1) i tailPtr :=
  ⟨⟨node.result.value,node.result.heap,read.bitOperations+tail.result.bitOperations+node.result.bitOperations+3*fee q⟩,
    by rw [node.next_eq,tail.next_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by rw [node.words_eq,tail.words_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by exact @extension_trans q H tail.result.heap node.result.heap tail.extended node.extended,
    by
      intro xs rep len zs zrep
      cases xs with
      | nil => simp at len
      | cons x xs =>
        have h:=price_list_head H large ptr x xs rep
        rw [←read_eq] at h
        have size : xs.length=n := by simp only [List.length_cons] at len; omega
        have t:=tail.represented xs h.2 size zs zrep
        have b:=node.represented _ t
        simpa only [List.map_cons,List.cons_append,List.nil_append,h.1] using b,
    by
      have t:=tail.charge; have b:=node.charge
      have r : read.bitOperations=9*fee q := by rw [read_eq,get_price_cost]
      rw [r]
      simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleActive

def activeStep {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q) (n i : Nat)
    (ifit : i<2^q) (tailPtr : Word q) (read : BitWork (Int × Word q)) (read_eq : read=getPrice H large ptr)
    (pf : Fits q (.finite read.value.1)) (tail : ActiveStage H large read.value.2 n i tailPtr)
    (room : H.next+(n+1)<2^q) : ActiveStage H large ptr (n+1) i tailPtr :=
  let node:=prependVertex tail.result.heap large [] tail.result.value 4
    (emptyVertices tail.result.heap large tail.result.value) (.boundary i (.active read.value.1)) ⟨ifit,pf⟩ (by
      change tail.result.heap.next+1<2^q
      rw [tail.next_eq]; omega)
  assembleActive H large ptr n i tailPtr read read_eq tail node

attribute [irreducible] activeStep

/-- The program follows stored critical-price tails, never a typed critical list. -/
def mapActive {q : Nat} (H : Heap q) (large : 12<2^q) (i : Nat) (ifit : i<2^q) (tailPtr : Word q) :
    (n : Nat) → (ptr : Word q) → PriceCursor H large ptr n → H.next+n<2^q → ActiveStage H large ptr n i tailPtr
  | 0,ptr,_,_ => ⟨⟨tailPtr,H,4*fee q⟩,by simp,by simp,extension_refl H,
      by intro xs rep len zs zrep; have eq:=List.length_eq_zero_iff.mp len; subst xs; exact zrep,by simp⟩
  | n+1,ptr,cert,room =>
    let read:=getPrice H large ptr
    let headCert:=price_cursor_head H large ptr n cert
    let tail:=mapActive H large i ifit tailPtr n read.value.2 headCert.2 (by omega)
    activeStep H large ptr n i ifit tailPtr read rfl headCert.1 tail room

attribute [irreducible] mapActive

structure BoundaryStage {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n i : Nat) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+(n+1)
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*(n+1)
  extended : Extension H result.heap
  represented : ∀xs,PricesRep H large source xs → xs.length=n → ∀zs,VerticesRep H large tail zs →
    VerticesRep result.heap large result.value (.boundary i .waiting::xs.map (fun h=>Vertex.boundary i (.active h))++zs)
  charge : result.bitOperations≤80*(n+1)*fee q

def assembleBoundary {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n i : Nat) (tail : Word q)
    (actives : ActiveStage H large source n i tail)
    (node : VStage actives.result.heap large [.boundary i .waiting] actives.result.value 58) : BoundaryStage H large source n i tail :=
  ⟨⟨node.result.value,node.result.heap,actives.result.bitOperations+node.result.bitOperations+8*fee q⟩,
    by rw [node.next_eq,actives.next_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by rw [node.words_eq,actives.words_eq]; simp only [List.length_cons,List.length_nil]; omega,
    by exact @extension_trans q H actives.result.heap node.result.heap actives.extended node.extended,
    by
      intro xs rep len zs zrep
      have a:=actives.represented xs rep len zs zrep
      have b:=node.represented _ a
      simpa only [List.cons_append,List.nil_append] using b,
    by have a:=actives.charge; have b:=node.charge
       simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleBoundary

def boundaryGroup {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (source : Word q)
    (cert : PriceCursor H large source n) (i : Nat) (ifit : i<2^q) (tail : Word q)
    (room : H.next+(n+1)<2^q) : BoundaryStage H large source n i tail :=
  let actives:=mapActive H large i ifit tail n source cert (by omega)
  let node:=prependVertex actives.result.heap large [] actives.result.value 4
    (emptyVertices actives.result.heap large actives.result.value) (.boundary i .waiting)
    ⟨ifit,zero_word_fits _⟩ (by change actives.result.heap.next+1<2^q; rw [actives.next_eq]; omega)
  assembleBoundary H large source n i tail actives node

attribute [irreducible] boundaryGroup

end VertexArena
end Ohlc
