import Ohlc.StorageRam

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

def allocate {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) : Action q (Word q) :=
  let segment : Word q := ⟨H.next,by omega⟩
  let reserved : Heap q := ⟨H.next+1,H.allocatedWords+n+2,H.memory⟩
  let h0 := writeWord reserved segment (zeroWord q) tag
  let h1 := writeWord h0.heap segment ⟨1,by omega⟩ ⟨n,by omega⟩
  let result := fillLoop segment space f n (Nat.le_refl _) h1.heap 0
  ⟨segment,result.heap,h0.bitOperations+h1.bitOperations+result.bitOperations+2*fee q⟩

theorem allocate_id {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) :
    (allocate H tag n space room f).value.val=H.next := rfl

theorem allocate_next {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) :
    (allocate H tag n space room f).heap.next=H.next+1 := by
  simp only [allocate,fill_next,writeWord,putWord]

theorem allocate_words {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) :
    (allocate H tag n space room f).heap.allocatedWords=H.allocatedWords+n+2 := by
  simp only [allocate,fill_words,writeWord,putWord]

theorem allocate_frame {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) (a : Word q) (old : a.val<H.next) :
    ∀b,(allocate H tag n space room f).heap.memory a b=H.memory a b := by
  have different : a≠(⟨H.next,by omega⟩ : Word q) := by intro eq; have h := congrArg Fin.val eq; dsimp only at h; omega
  intro b
  dsimp only [allocate]
  rw [fill_frame _ _ _ _ _ _ _ _ different]
  simp only [writeWord,putWord]
  simp only [different,false_and,if_false]

theorem allocate_tag {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) :
    (allocate H tag n space room f).heap.memory (allocate H tag n space room f).value (zeroWord q)=tag := by
  dsimp only [allocate]
  rw [fill_memory]
  simp only [zeroWord]
  rw [dif_neg (by omega)]
  simp [writeWord,putWord]

theorem allocate_length {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) :
    ((allocate H tag n space room f).heap.memory (allocate H tag n space room f).value ⟨1,by omega⟩).val=n := by
  dsimp only [allocate]
  rw [fill_memory]
  rw [dif_neg (by dsimp only; omega)]
  simp [writeWord,putWord]

theorem allocate_payload {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) (i : Fin n) :
    (allocate H tag n space room f).heap.memory (allocate H tag n space room f).value ⟨i.val+2,by have h := i.isLt; omega⟩=(f i).value := by
  dsimp only [allocate]
  rw [fill_memory]
  rw [dif_pos (by have h := i.isLt; exact ⟨rfl,by dsimp only; omega,by dsimp only; omega⟩)]
  congr 1

theorem allocate_cost {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) (B : Nat)
    (bound : ∀i,(f i).bitOperations≤B) :
    (allocate H tag n space room f).bitOperations≤n*(B+2*fee q)+5*fee q := by
  have loop := fill_cost (⟨H.next,by omega⟩ : Word q) space f B bound n (Nat.le_refl _)
    (writeWord (writeWord (⟨H.next+1,H.allocatedWords+n+2,H.memory⟩ : Heap q) ⟨H.next,by omega⟩ (zeroWord q) tag).heap
      ⟨H.next,by omega⟩ ⟨1,by omega⟩ ⟨n,by omega⟩).heap 0
  dsimp only [allocate,writeWord]
  dsimp only [writeWord] at loop
  simp only [Nat.zero_add] at loop
  omega

theorem allocate_fresh {q : Nat} (H : Heap q) (tag : Word q) (n : Nat) (space : n+2<2^q)
    (room : H.next+1<2^q) (f : Fin n → BitWork (Word q)) (old : Word q) (valid : old.val<H.next) :
    old≠(allocate H tag n space room f).value := by
  intro eq
  have h := congrArg Fin.val eq
  rw [allocate_id] at h
  omega

end Storage
end Ohlc
