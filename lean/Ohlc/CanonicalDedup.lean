import Ohlc.CanonicalEquality
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

theorem same_length_rep_unique {q : Nat} (H : Heap q) (large : 12<2^q) (ptr : Word q)
    (xs ys : List Vertex) (len : xs.length=ys.length) (xr : VerticesRep H large ptr xs)
    (yr : VerticesRep H large ptr ys) : xs=ys := by
  induction xs generalizing ptr ys with
  | nil=>have eq:=List.length_eq_zero_iff.mp len.symm; exact eq.symm
  | cons x xs ih=>
    cases ys with
    | nil=>simp at len
    | cons y ys=>
      have a:=vertices_head H large ptr x xs xr
      have b:=vertices_head H large ptr y ys yr
      have eq : x=y := a.1.symm.trans b.1
      have tails:=ih _ _ (by simpa using len) a.2 b.2; rw [eq,tails]

structure KeepStage {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (tail : Word q) (hit : Bool) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+(if hit then 0 else 1)
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*(if hit then 0 else 1)
  extended : Extension H result.heap
  represented : ∀xs,VerticesRep H large tail xs →
    VerticesRep result.heap large result.value (if hit then xs else v::xs)
  charge : result.bitOperations≤48*fee q

def keepStored {q : Nat} (H : Heap q) (large : 12<2^q) (v : Vertex) (fits : VertexFits q v)
    (tail : Word q) (hit : Bool) (room : H.next+1<2^q) : KeepStage H large v tail hit :=
  if h:hit=true then
    ⟨⟨tail,H,4*fee q⟩,by simp [h],by simp [h],extension_refl H,
      by intro xs rep; simpa only [h,if_true] using rep,by dsimp; omega⟩
  else
    let node:=storedVertexStage H large v fits tail room
    ⟨node.result,by simpa [h] using node.next_eq,by simpa [h] using node.words_eq,
      node.extended,by intro xs rep; simpa [h] using node.represented xs rep,node.charge⟩

structure DedupStage {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n : Nat) where
  result : Action q (Word q × Nat)
  count_le : result.value.2≤n
  next_eq : result.heap.next=H.next+result.value.2
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*result.value.2
  extended : Extension H result.heap
  represented : ∀xs,VerticesRep H large source xs → xs.length=n →
    VerticesRep result.heap large result.value.1 (Bridge.unique xs)
  count_exact : ∀xs,VerticesRep H large source xs → xs.length=n → result.value.2=(Bridge.unique xs).length
  charge : result.bitOperations≤(50*n^2+150*n+4)*fee q

def assembleDedup {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (n : Nat)
    (read : BitWork (Vertex × Word q)) (read_eq : read=getVertex H large source)
    (rest : DedupStage H large read.value.2 n)
    (test : BitWork Bool) (test_eq : test=memberStored rest.result.heap large rest.result.value.2 rest.result.value.1 read.value.1)
    (node : KeepStage rest.result.heap large read.value.1 rest.result.value.1 test.value)
    (fits : VertexFits q read.value.1)
    (all : ∀xs,VerticesRep H large read.value.2 xs → xs.length=n → ∀v∈xs,VertexFits q v)
    (witness : ∃xs,VerticesRep H large read.value.2 xs ∧ xs.length=n) : DedupStage H large source (n+1) := by
  let count:=rest.result.value.2+(if test.value then 0 else 1)
  have casesExact : ∀xs,VerticesRep H large source xs → xs.length=n+1 →
      VerticesRep node.result.heap large node.result.value (Bridge.unique xs) ∧ count=(Bridge.unique xs).length := by
    intro xs rep len
    cases xs with
    | nil=>simp at len
    | cons v vs=>
      have h:=vertices_head H large source v vs rep
      rw [←read_eq] at h
      have size : vs.length=n := by simp only [List.length_cons] at len; omega
      have suffix:=rest.represented vs h.2 size
      have countEq:=rest.count_exact vs h.2 size
      have sem : test.value=true ↔ v∈Bridge.unique vs := by
        rw [test_eq,countEq,h.1]
        exact member_stored_value _ large _ _ suffix v
      have stored:=node.represented _ suffix
      by_cases yes : test.value=true
      · have mem:=sem.mp yes
        simpa [Bridge.unique,yes,mem,count,countEq] using And.intro stored (by rfl : (Bridge.unique vs).length=(Bridge.unique vs).length)
      · have mem : v∉Bridge.unique vs := fun m=>yes (sem.mpr m)
        constructor
        · simpa [Bridge.unique,yes,mem,h.1] using stored
        · simp [Bridge.unique,yes,mem,count,countEq]
  have nodeCost:=node.charge
  have testCost : test.bitOperations≤(40*n+4)*fee q := by
    obtain ⟨vs,vsrep,vslen⟩:=witness
    have suffix:=rest.represented vs vsrep vslen
    have countEq:=rest.count_exact vs vsrep vslen
    rw [test_eq,countEq]
    have c:=member_stored_cost rest.result.heap large (Bridge.unique vs) _ suffix _ fits
      (fun v hv=>all vs vsrep vslen v ((Bridge.mem_unique vs v).mp hv))
    exact Nat.le_trans c (Nat.mul_le_mul_right (fee q) (by have size:=Efficient.unique_length vs; omega))
  refine ⟨⟨(node.result.value,count),node.result.heap,read.bitOperations+rest.result.bitOperations+test.bitOperations+node.result.bitOperations+20*fee q⟩,
    by have bound:=rest.count_le; dsimp only [count]; split <;> omega,
    by rw [node.next_eq,rest.next_eq]; dsimp only [count]; omega,
    by rw [node.words_eq,rest.words_eq]; dsimp only [count]; omega,
    @extension_trans q H rest.result.heap node.result.heap rest.extended node.extended,
    by intro xs rep len; exact (casesExact xs rep len).1,
    by intro xs rep len; exact (casesExact xs rep len).2,?_⟩
  have rc:=rest.charge
  have r : read.bitOperations=17*fee q := by rw [read_eq,get_vertex_cost]
  rw [r]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at rc testCost ⊢
  omega

attribute [irreducible] assembleDedup

def dedupStored {q : Nat} (H : Heap q) (large : 12<2^q) : (n : Nat) → (source : Word q) →
    VertexCursor H large source n → H.next+n<2^q → DedupStage H large source n
  | 0,source,_,_ => ⟨⟨(⟨0,by omega⟩,0),H,4*fee q⟩,by dsimp; omega,by simp,by simp,extension_refl H,
      by intro xs rep len; have eq:=List.length_eq_zero_iff.mp len; subst xs; exact .nil,
      by intro xs rep len; have eq:=List.length_eq_zero_iff.mp len; subst xs; rfl,by simp⟩
  | n+1,source,cert,room =>
    let read:=getVertex H large source
    let head:=vertex_cursor_head H large source n cert
    let rest:=dedupStored H large n read.value.2 head.2 (by omega)
    let test:=memberStored rest.result.heap large rest.result.value.2 rest.result.value.1 read.value.1
    let node:=keepStored rest.result.heap large read.value.1 head.1 rest.result.value.1 test.value (by
      rw [rest.next_eq]; have c:=rest.count_le; omega)
    assembleDedup H large source n read rfl rest test rfl node head.1
      (by intro xs rep len; obtain ⟨ys,size,ysrep,all⟩:=head.2
          have eq : xs=ys := same_length_rep_unique H large _ xs ys (by omega) rep ysrep
          subst ys; exact all)
      (by obtain ⟨xs,len,rep,all⟩:=head.2; exact ⟨xs,rep,len⟩)

attribute [irreducible] dedupStored

end CanonicalArena
end Ohlc

