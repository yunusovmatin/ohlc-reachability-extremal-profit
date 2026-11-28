import Ohlc.GraphFrontBounds

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

abbrev Word (q : Nat) := Fin (2^q)

def zeroWord (q : Nat) : Word q := ⟨0,Nat.two_pow_pos _⟩

structure Address (q : Nat) where
  segment : Word q
  offset : Word q
  deriving DecidableEq

def encodeAddress {q : Nat} (a : Address q) : Nat × Nat := (a.segment.val,a.offset.val)

def decodeAddress (q : Nat) (x y : Nat) : Option (Address q) :=
  if hx : x<2^q then if hy : y<2^q then some ⟨⟨x,hx⟩,⟨y,hy⟩⟩ else none else none

theorem decode_encode_address {q : Nat} (a : Address q) :
    decodeAddress q (encodeAddress a).1 (encodeAddress a).2=some a := by
  cases a with
  | mk s o => simp only [encodeAddress,decodeAddress,dif_pos s.isLt,dif_pos o.isLt]

theorem encode_address_injective {q : Nat} (a b : Address q) (h : encodeAddress a=encodeAddress b) : a=b := by
  cases a; cases b
  simp only [encodeAddress,Prod.mk.injEq] at h
  obtain ⟨s,o⟩ := h
  cases Fin.ext s
  cases Fin.ext o
  rfl

theorem word_width {q : Nat} (positive : 1≤q) (x : Word q) : natWidth x.val≤q :=
  nat_width_of_magnitude _ _ positive x.isLt

theorem address_width {q : Nat} (positive : 1≤q) (a : Address q) :
    natWidth (encodeAddress a).1+natWidth (encodeAddress a).2≤2*q := by
  have s := word_width positive a.segment
  have o := word_width positive a.offset
  dsimp only [encodeAddress]; omega

/-- Explicit binary-cost word RAM schedule. An access transfers one q-bit word
    using a two-word segmented address. It is not a constant-time heap call. -/
def fee (q : Nat) : Nat := 2048*(q+3)^2

structure Heap (q : Nat) where
  next : Nat
  allocatedWords : Nat
  memory : Word q → Word q → Word q

def emptyHeap (q : Nat) : Heap q := ⟨1,0,fun _ _ => zeroWord q⟩

structure Action (q : Nat) (α : Type) where
  value : α
  heap : Heap q
  bitOperations : Nat

def readWord {q : Nat} (H : Heap q) (s o : Word q) : BitWork (Word q) :=
  ⟨H.memory s o,fee q⟩

def putWord {q : Nat} (H : Heap q) (s o x : Word q) : Heap q :=
  ⟨H.next,H.allocatedWords,fun a b => if a=s ∧ b=o then x else H.memory a b⟩

def writeWord {q : Nat} (H : Heap q) (s o x : Word q) : Action q Unit :=
  ⟨(),putWord H s o x,fee q⟩

theorem put_same {q : Nat} (H : Heap q) (s o x : Word q) : (putWord H s o x).memory s o=x := by
  simp [putWord]

theorem put_other_segment {q : Nat} (H : Heap q) (s o x a : Word q) (different : a≠s) :
    ∀b,(putWord H s o x).memory a b=H.memory a b := by intro b; simp [putWord,different]

theorem put_other_offset {q : Nat} (H : Heap q) (s o x a b : Word q) (different : b≠o) :
    (putWord H s o x).memory a b=H.memory a b := by simp [putWord,different]

/-- Fill in decreasing offset order. The value transition is a tail loop;
    cost bookkeeping is ghost state. Each word is explicitly written once. -/
def fillLoop {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q)) :
    (remaining : Nat) → remaining≤n → Heap q → Nat → Action q Unit
  | 0,_,H,cost => ⟨(),H,cost+fee q⟩
  | k+1,h,H,cost =>
      let item := f ⟨k,by omega⟩
      let offset : Word q := ⟨k+2,by omega⟩
      let written := writeWord H s offset item.value
      fillLoop s space f k (by omega) written.heap (cost+item.bitOperations+written.bitOperations+fee q)

theorem fill_next {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q))
    (k : Nat) (hk : k≤n) (H : Heap q) (cost : Nat) :
    (fillLoop s space f k hk H cost).heap.next=H.next := by
  induction k generalizing H cost with
  | zero => rfl
  | succ k ih => simp only [fillLoop,ih,writeWord,putWord]

theorem fill_words {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q))
    (k : Nat) (hk : k≤n) (H : Heap q) (cost : Nat) :
    (fillLoop s space f k hk H cost).heap.allocatedWords=H.allocatedWords := by
  induction k generalizing H cost with
  | zero => rfl
  | succ k ih => simp only [fillLoop,ih,writeWord,putWord]

theorem fill_frame {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q))
    (k : Nat) (hk : k≤n) (H : Heap q) (cost : Nat) (a : Word q) (ha : a≠s) :
    ∀b,(fillLoop s space f k hk H cost).heap.memory a b=H.memory a b := by
  induction k generalizing H cost with
  | zero => intro b; rfl
  | succ k ih =>
    intro b
    simp only [fillLoop,ih,writeWord,put_other_segment _ _ _ _ _ ha]

theorem fill_memory {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q))
    (k : Nat) (hk : k≤n) (H : Heap q) (cost : Nat) (a b : Word q) :
    (fillLoop s space f k hk H cost).heap.memory a b=
      if h : a=s ∧ 2≤b.val ∧ b.val<k+2 then (f ⟨b.val-2,by omega⟩).value else H.memory a b := by
  induction k generalizing H cost with
  | zero => simp only [fillLoop]; rw [dif_neg (by intro h; omega)]
  | succ k ih =>
    simp only [fillLoop,ih,writeWord,putWord]
    split
    · rename_i h
      split
      · rfl
      · rename_i no; exfalso; apply no; exact ⟨h.1,h.2.1,by omega⟩
    · rename_i no
      split
      · rename_i eq
        split
        · apply congrArg (fun i : Fin n => (f i).value)
          apply Fin.ext
          change k=b.val-2
          have bo := congrArg Fin.val eq.2
          dsimp only at bo
          omega
        · rename_i bad; exfalso; apply bad; exact ⟨eq.1,by have h := congrArg Fin.val eq.2; dsimp only at h; omega,
            by have h := congrArg Fin.val eq.2; dsimp only at h; omega⟩
      · rename_i diff
        split
        · rename_i good
          exfalso
          apply diff
          refine ⟨good.1,Fin.ext ?_⟩
          dsimp only
          by_cases less : b.val<k+2
          · exact False.elim (no ⟨good.1,good.2.1,less⟩)
          · omega
        · rfl

theorem fill_cost {q n : Nat} (s : Word q) (space : n+2<2^q) (f : Fin n → BitWork (Word q))
    (B : Nat) (bound : ∀i,(f i).bitOperations≤B) (k : Nat) (hk : k≤n) (H : Heap q) (cost : Nat) :
    (fillLoop s space f k hk H cost).bitOperations≤cost+k*(B+2*fee q)+fee q := by
  induction k generalizing H cost with
  | zero => dsimp only [fillLoop]; omega
  | succ k ih =>
    have later :=  ih (show k≤n by omega)
      (writeWord H s ⟨k+2,by omega⟩ (f ⟨k,by omega⟩).value).heap
      (cost+(f ⟨k,by omega⟩).bitOperations+fee q+fee q)
    have head := bound ⟨k,by omega⟩
    dsimp only [writeWord] at later
    dsimp only [fillLoop,writeWord]
    simp only [Nat.succ_mul,Nat.mul_add] at later ⊢
    omega

end Storage
end Ohlc
