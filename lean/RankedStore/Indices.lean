import MatrixStore

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def indexWord {q n : Nat} (dim : Dimension q n) (i : Fin n) : Word q:=
  ⟨i.val,by have h:=i.isLt;dsimp only [Dimension] at dim;omega⟩

inductive IndexRep {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) : Word q→List (Fin n)→Prop where
  | nil : IndexRep H large dim (zeroWord q) []
  | cons (ptr tail : Word q) (i : Fin n) (xs : List (Fin n))
      (node : RefNode H large ptr (indexWord dim i) tail)
      (rest : IndexRep H large dim tail xs) : IndexRep H large dim ptr (i::xs)

def Valid {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (ptr : Word q) (m : Nat) : Prop:=
  ∃xs : List (Fin n),xs.length=m ∧ IndexRep H large dim ptr xs

theorem index_cons {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (i : Fin n) (xs : List (Fin n)) (rep : IndexRep H large dim ptr (i::xs)) :
    ∃tail,RefNode H large ptr (indexWord dim i) tail ∧ IndexRep H large dim tail xs := by
  cases rep with | cons ptr tail i xs node rest=>exact ⟨tail,node,rest⟩

theorem index_extension {q n : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (xs : List (Fin n)) (rep : IndexRep H large dim ptr xs) : IndexRep J large dim ptr xs := by
  induction rep with
  | nil=>exact .nil
  | cons ptr tail i xs node rest ih=>exact .cons ptr tail i xs (ref_node_extension ext large ptr _ tail node) ih

def NonemptyIndex {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (ptr : Word q) : Prop:=
  ∃i xs,IndexRep H large dim ptr (i::xs)

theorem valid_nonempty {q n m : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : Valid H large dim ptr (m+1)) : NonemptyIndex H large dim ptr := by
  obtain ⟨xs,len,rep⟩:=valid
  cases xs with
  | nil=>simp only [List.length_nil] at len;omega
  | cons i xs=>exact ⟨i,xs,rep⟩

def readIndex {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : NonemptyIndex H large dim ptr) : BitWork (Fin n×Word q):=
  let node:=getRef H large ptr
  let small : node.value.1.val<n:=by
    obtain ⟨i,xs,rep⟩:=valid
    obtain ⟨tail,rep,rest⟩:=index_cons H large dim ptr i xs rep
    rw [get_ref_exact H large ptr (indexWord dim i) tail rep]
    exact i.isLt
  ⟨(⟨node.value.1.val,small⟩,node.value.2),node.bitOperations+4*fee q⟩

theorem read_index_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr tail : Word q) (i : Fin n) (xs : List (Fin n)) (valid : NonemptyIndex H large dim ptr)
    (node : RefNode H large ptr (indexWord dim i) tail) : (readIndex H large dim ptr valid).value=(i,tail) := by
  apply Prod.ext
  · apply Fin.ext
    change (getRef H large ptr).value.1.val=i.val
    rw [get_ref_exact H large ptr (indexWord dim i) tail node]
    rfl
  · change (getRef H large ptr).value.2=tail
    rw [get_ref_exact H large ptr (indexWord dim i) tail node]

theorem read_index_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : NonemptyIndex H large dim ptr) :
    (readIndex H large dim ptr valid).bitOperations=10*fee q := by
  dsimp only [readIndex];rw [get_ref_cost];omega

theorem valid_tail {q n m : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : Valid H large dim ptr (m+1)) :
    Valid H large dim (readIndex H large dim ptr (valid_nonempty H large dim ptr valid)).value.2 m := by
  obtain ⟨xs,len,rep⟩:=valid
  cases xs with
  | nil=>simp only [List.length_nil] at len;omega
  | cons i xs=>
    obtain ⟨tail,node,rest⟩:=index_cons H large dim ptr i xs rep
    refine ⟨xs,by simp only [List.length_cons] at len;omega,?_⟩
    rw [read_index_exact H large dim ptr tail i xs _ node]
    exact rest

def readRank {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n) (i : Fin n) : BitWork (Word q):=
  let word:=readWord H labels (payloadOffset dim i)
  ⟨word.value,word.bitOperations+2*fee q⟩

def labelView {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n) : Vector Nat n:=
  Vector.ofFn (fun i=>(readRank H labels dim i).value.val)

theorem read_rank_cost {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n) (i : Fin n) :
    (readRank H labels dim i).bitOperations=3*fee q:=by dsimp only [readRank,readWord];omega

theorem label_view_frame {q n : Nat} {H J : Heap q} (ext : Extension H J) (labels : Word q)
    (live : labels.val<H.next) (dim : Dimension q n) : labelView J labels dim=labelView H labels dim := by
  apply Vector.ext
  intro i hi
  simp only [labelView,Vector.getElem_ofFn,readRank,readWord,ext.frame labels live]

def rankLe {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n) (x y : Fin n) : BitWork Bool:=
  let a:=readRank H labels dim x
  let b:=readRank H labels dim y
  ⟨decide (a.value.val≤b.value.val),a.bitOperations+b.bitOperations+
    school (natWidth a.value.val) (natWidth b.value.val)+4*fee q⟩

theorem rank_le_value {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n) (x y : Fin n) :
    (rankLe H labels dim x y).value=decide ((labelView H labels dim)[x.val]≤(labelView H labels dim)[y.val]) := by
  simp only [rankLe,labelView,Vector.getElem_ofFn]

theorem rank_le_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (labels : Word q) (dim : Dimension q n) (x y : Fin n) :
    (rankLe H labels dim x y).bitOperations≤11*fee q := by
  have pos : 1≤q:=by cases q with | zero=>simp at large | succ k=>omega
  have a:=word_width pos (readRank H labels dim x).value
  have b:=word_width pos (readRank H labels dim y).value
  have cmp:=padded_school q _ _ (show natWidth (readRank H labels dim x).value.val≤q+5 by omega)
    (show natWidth (readRank H labels dim y).value.val≤q+5 by omega)
  dsimp only [rankLe];rw [read_rank_cost,read_rank_cost];omega

theorem label_view_rank_rep {q n : Nat} (H : Heap q) (labels : Word q) (dim : Dimension q n)
    (values : Vector Nat n) (space : values.toList.length+2<2^q) (rep : RankRep H labels values.toList space 4) :
    labelView H labels dim=values := by
  apply Vector.ext
  intro i hi
  have value:=rep.contents ⟨i,by rw [Vector.length_toList];exact hi⟩
  simpa only [labelView,Vector.getElem_ofFn,readRank,readWord,payloadOffset,Vector.getElem_toList] using value

end RankedStore
end Ohlc
