import Ohlc.VertexGeneration

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def boundarySequence (k : Nat) (xs : List Int) : List Vertex :=
  (List.range k).flatMap (fun i=>.boundary i .waiting::xs.map (fun h=>Vertex.boundary i (.active h)))

theorem boundary_sequence_succ (k : Nat) (xs : List Int) :
    boundarySequence (k+1) xs=boundarySequence k xs++(.boundary k .waiting::xs.map (fun h=>Vertex.boundary k (.active h))) := by
  simp [boundarySequence,List.range_succ,List.flatMap_append]

theorem price_cursor_extension {q : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (ptr : Word q) (n : Nat) (cert : PriceCursor H large ptr n) : PriceCursor J large ptr n := by
  obtain ⟨xs,len,rep,all⟩:=cert
  exact ⟨xs,len,prices_rep_extension ext large ptr xs rep,all⟩

structure BoundariesStage {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (m k : Nat) (tail : Word q) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+k*(m+1)
  words_eq : result.heap.allocatedWords=H.allocatedWords+7*(k*(m+1))
  extended : Extension H result.heap
  represented : ∀xs,PricesRep H large source xs → xs.length=m → ∀zs,VerticesRep H large tail zs →
    VerticesRep result.heap large result.value (boundarySequence k xs++zs)
  charge : result.bitOperations≤(100*k*(m+1)+4)*fee q

def assembleBoundaries {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (m k : Nat) (tail : Word q)
    (group : BoundaryStage H large source m k tail)
    (lower : BoundariesStage group.result.heap large source m k group.result.value) :
    BoundariesStage H large source m (k+1) tail :=
  ⟨⟨lower.result.value,lower.result.heap,group.result.bitOperations+lower.result.bitOperations+10*fee q⟩,
    by rw [lower.next_eq,group.next_eq]; simp only [Nat.add_mul,Nat.one_mul]; omega,
    by rw [lower.words_eq,group.words_eq]; simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul]; omega,
    by exact @extension_trans q H group.result.heap lower.result.heap group.extended lower.extended,
    by
      intro xs rep len zs zrep
      have gr:=group.represented xs rep len zs zrep
      have prices:=prices_rep_extension group.extended large source xs rep
      have lo:=lower.represented xs prices len _ gr
      simpa only [boundary_sequence_succ,List.append_assoc] using lo,
    by
      have g:=group.charge; have l:=lower.charge
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assembleBoundaries

def boundaryGroups {q : Nat} (H : Heap q) (large : 12<2^q) (source : Word q) (m : Nat)
    (cert : PriceCursor H large source m) : (k : Nat) → k<2^q → (tail : Word q) →
    H.next+k*(m+1)<2^q → BoundariesStage H large source m k tail
  | 0,_,tail,_ => ⟨⟨tail,H,4*fee q⟩,by simp,by simp,extension_refl H,
      by intro xs rep len zs zrep; exact zrep,by simp⟩
  | k+1,fit,tail,room =>
    let group:=boundaryGroup H large m source cert k (by omega) tail (by
      simp only [Nat.add_mul,Nat.one_mul] at room; omega)
    let lower:=boundaryGroups group.result.heap large source m (price_cursor_extension group.extended large source m cert)
      k (by omega) group.result.value (by
        rw [group.next_eq]; simp only [Nat.add_mul,Nat.one_mul] at room; omega)
    assembleBoundaries H large source m k tail group lower

attribute [irreducible] boundaryGroups

end VertexArena
end Ohlc
