import RankedStore.Sort

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore
attribute [local irreducible] putIndex

/-- All finite indices are produced from the stored scalar dimension. The
    lists appearing in generate_rep are proof-only order specifications. -/
def generateCore {q n : Nat} (large : 12<2^q) (dim : Dimension q n) :
    (m : Nat)→m≤n→(H : Heap q)→Word q→H.next+m<2^q→Action q (Word q)
  | 0,_,H,head,_=>⟨head,H,fee q⟩
  | m+1,hm,H,head,room=>
    let node:=putIndex H large dim (⟨m,by omega⟩ : Fin n) head (by omega)
    let tail:=generateCore large dim m (by omega) node.heap node.value (by rw [put_index_next];omega)
    ⟨tail.value,tail.heap,node.bitOperations+tail.bitOperations+8*fee q⟩

theorem generate_next {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+m<2^q) :
    (generateCore large dim m hm H head room).heap.next=H.next+m := by
  induction m generalizing H head with
  | zero=>simp only [generateCore,Nat.add_zero]
  | succ m ih=>dsimp only [generateCore];rw [ih,put_index_next];omega

theorem generate_words {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+m<2^q) :
    (generateCore large dim m hm H head room).heap.allocatedWords=H.allocatedWords+4*m := by
  induction m generalizing H head with
  | zero=>simp only [generateCore,Nat.mul_zero,Nat.add_zero]
  | succ m ih=>dsimp only [generateCore];rw [ih,put_index_words];omega

theorem generate_extension {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+m<2^q) :
    Extension H (generateCore large dim m hm H head room).heap := by
  induction m generalizing H head with
  | zero=>exact extension_refl H
  | succ m ih=>
    dsimp only [generateCore]
    exact extension_trans (put_index_extension H large dim _ head _) (ih (by omega) _ _ _)

theorem generate_rep {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+m<2^q)
    (xs : List (Fin n)) (rep : IndexRep H large dim head xs) :
    IndexRep (generateCore large dim m hm H head room).heap large dim
      (generateCore large dim m hm H head room).value (below n m hm++xs) := by
  induction m generalizing H head xs with
  | zero=>exact rep
  | succ m ih=>
    let node:=putIndex H large dim (⟨m,by omega⟩ : Fin n) head (show H.next+1<2^q by omega)
    have start:=put_index_rep H large dim (⟨m,by omega⟩ : Fin n) head (show H.next+1<2^q by omega) xs rep
    have result:=ih (by omega) node.heap node.value (by dsimp only [node];rw [put_index_next];omega)
      ((⟨m,by omega⟩ : Fin n)::xs) start
    simpa only [generateCore,below,List.append_assoc,List.singleton_append] using result

theorem generate_cost {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (m : Nat) (hm : m≤n) (H : Heap q) (head : Word q) (room : H.next+m<2^q) :
    (generateCore large dim m hm H head room).bitOperations≤(24*m+1)*fee q := by
  induction m generalizing H head with
  | zero=>simp only [generateCore,Nat.mul_zero,Nat.zero_add,Nat.one_mul];exact Nat.le_refl _
  | succ m ih=>
    let node:=putIndex H large dim (⟨m,by omega⟩ : Fin n) head (show H.next+1<2^q by omega)
    have pc:=put_index_cost H large dim (⟨m,by omega⟩ : Fin n) head (show H.next+1<2^q by omega)
    have tail:=ih (by omega) node.heap node.value (by dsimp only [node];rw [put_index_next];omega)
    change node.bitOperations≤15*fee q at pc
    dsimp only [generateCore]
    change node.bitOperations+_+8*fee q≤_
    dsimp only [node] at pc tail ⊢
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at pc tail ⊢
    omega

def generate {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+n<2^q) : IndexResult H large dim n n (32*(n+1)) := by
  let result:=generateCore large dim n (Nat.le_refl _) H (zeroWord q) room
  refine ⟨result,generate_extension large dim n (Nat.le_refl _) H _ room,
    Nat.le_of_eq (generate_next large dim n (Nat.le_refl _) H _ room),
    Nat.le_of_eq (generate_words large dim n (Nat.le_refl _) H _ room),?_,?_⟩
  · have rep:=generate_rep large dim n (Nat.le_refl _) H (zeroWord q) room [] IndexRep.nil
    rw [List.append_nil,below_full] at rep
    exact ⟨List.finRange n,List.length_finRange,rep⟩
  · have cost:=generate_cost large dim n (Nat.le_refl _) H (zeroWord q) room
    change result.bitOperations≤_ at cost
    change result.bitOperations≤_
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at cost ⊢
    omega

theorem generate_indices_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (room : H.next+n<2^q) :
    IndexRep (generate H large dim room).result.heap large dim (generate H large dim room).result.value
      (NumericalBit.indices q n).value := by
  rw [NumericalBit.indices_value]
  have rep:=generate_rep large dim n (Nat.le_refl _) H (zeroWord q) room [] IndexRep.nil
  simpa only [List.append_nil,below_full] using rep

end RankedStore
end Ohlc
