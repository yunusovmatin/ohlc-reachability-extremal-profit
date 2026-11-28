import Ohlc.VertexBoundaries

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace VertexArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena

def postSequence (n : Nat) : List Vertex := (List.range n).flatMap (fun i=>[Vertex.postLoss i false,.postLoss i true])

theorem post_sequence_succ (n : Nat) : postSequence (n+1)=postSequence n++[.postLoss n false,.postLoss n true] := by
  simp [postSequence,List.range_succ,List.flatMap_append]

theorem post_sequence_length (n : Nat) : (postSequence n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [post_sequence_succ,List.length_append,ih]; simp; omega

def terminalGroup {q : Nat} (H : Heap q) (large : 12<2^q) (tail : Word q) (room : H.next+3<2^q) :
    VStage H large [.terminal .live,.terminal .nonloss,.terminal .loss] tail 166 :=
  let a:=prependVertex H large [] tail 4 (emptyVertices H large tail) (.terminal .loss)
    ⟨by dsimp only [vertexIndex]; omega,zero_word_fits _⟩ (by change H.next+1<2^q; omega)
  let b:=prependVertex H large [.terminal .loss] tail 58 a (.terminal .nonloss)
    ⟨by dsimp only [vertexIndex]; omega,zero_word_fits _⟩ (by rw [a.next_eq]; simp; omega)
  prependVertex H large [.terminal .nonloss,.terminal .loss] tail 112 b (.terminal .live)
    ⟨by dsimp only [vertexIndex]; omega,zero_word_fits _⟩ (by rw [b.next_eq]; simp; omega)

attribute [irreducible] terminalGroup

def postPair {q : Nat} (H : Heap q) (large : 12<2^q) (i : Nat) (fit : i<2^q) (tail : Word q)
    (room : H.next+2<2^q) : VStage H large [.postLoss i false,.postLoss i true] tail 112 :=
  let a:=prependVertex H large [] tail 4 (emptyVertices H large tail) (.postLoss i true)
    ⟨fit,zero_word_fits _⟩ (by change H.next+1<2^q; omega)
  prependVertex H large [.postLoss i true] tail 58 a (.postLoss i false)
    ⟨fit,zero_word_fits _⟩ (by rw [a.next_eq]; simp; omega)

attribute [irreducible] postPair

def assemblePosts {q : Nat} (H : Heap q) (large : 12<2^q) (n : Nat) (tail : Word q)
    (group : VStage H large [.postLoss n false,.postLoss n true] tail 112)
    (lower : VStage group.result.heap large (postSequence n) group.result.value (130*n+4)) :
    VStage H large (postSequence (n+1)) tail (130*(n+1)+4) :=
  ⟨⟨lower.result.value,lower.result.heap,group.result.bitOperations+lower.result.bitOperations+10*fee q⟩,
    by rw [lower.next_eq,group.next_eq,post_sequence_succ,List.length_append]; simp; omega,
    by rw [lower.words_eq,group.words_eq,post_sequence_succ,List.length_append]; simp; omega,
    by exact @extension_trans q H group.result.heap lower.result.heap group.extended lower.extended,
    by
      intro zs rep
      have gr:=group.represented zs rep
      have lo:=lower.represented _ gr
      simpa only [post_sequence_succ,List.append_assoc] using lo,
    by have g:=group.charge; have l:=lower.charge
       simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *; omega⟩

attribute [irreducible] assemblePosts

def postGroups {q : Nat} (H : Heap q) (large : 12<2^q) :
    (n : Nat) → n<2^q → (tail : Word q) → H.next+2*n<2^q → VStage H large (postSequence n) tail (130*n+4)
  | 0,_,tail,_ => emptyVertices H large tail
  | n+1,fit,tail,room =>
    let group:=postPair H large n (by omega) tail (by simp only [Nat.mul_add] at room; omega)
    let lower:=postGroups group.result.heap large n (by omega) group.result.value (by
      rw [group.next_eq]; simp only [List.length_cons,List.length_nil,Nat.mul_add] at room ⊢; omega)
    assemblePosts H large n tail group lower

attribute [irreducible] postGroups

end VertexArena
end Ohlc
