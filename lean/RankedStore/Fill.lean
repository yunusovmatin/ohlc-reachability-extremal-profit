import RankedStore.Column

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def replacement {q n : Nat} (H : Heap q) (d col : Word q) (dim : Dimension q n) (k i j : Fin n) : BitWork (Wire q):=
  if j=k then
    let x:=readWire H col dim i
    ⟨x.value,x.bitOperations+3*fee q⟩
  else
    let x:=readEncoded H d dim i j
    ⟨x.value,x.bitOperations+3*fee q⟩

theorem replacement_cost {q n : Nat} (H : Heap q) (d col : Word q) (dim : Dimension q n) (k i j : Fin n) :
    (replacement H d col dim k i j).bitOperations≤9*fee q := by
  dsimp only [replacement]
  split
  · dsimp only [readWire,readWord];omega
  · dsimp only;rw [read_encoded_cost];omega

theorem replacement_value {q n : Nat} (H : Heap q) (d col : Word q) (dim : Dimension q n)
    (D : Dense n) (C : Fin n→Weight) (drep : MatrixRep H d dim D) (crep : RowRep H col dim C) (k i j : Fin n) :
    decodeWire (replacement H d col dim k i j).value=if j=k then C i else entries D i j := by
  by_cases eq : j=k
  · simp only [replacement,if_pos eq]
    exact crep.contents i
  · simp only [replacement,if_neg eq]
    exact read_encoded_value H d dim D drep i j

theorem reference_fill_formula {n : Nat} (q : Nat) (A D : Dense n) (k : Fin n) :
    (NumericalBit.fill q A D k).value=tabulate (fun i j=>if j=k then
      (NumericalBit.column q A D k i (NumericalBit.indices q n).value).value else entries D i j) := by
  simp only [NumericalBit.fill,NumericalBit.matrix_value,NumericalBit.row_value]
  apply congrArg tabulate
  funext i j
  by_cases eq : j=k
  · simp [if_pos eq]
  · simp only [if_neg eq,NumericalBit.read_value]

def fill {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) : Action q (Word q):=
  let col:=storeColumn H large a d dim k fits (by omega)
  let result:=materialise col.heap large dim (by rw [store_column_next];omega) (replacement col.heap d col.value dim k)
  ⟨result.value,result.heap,col.bitOperations+result.bitOperations+16*fee q⟩

attribute [local irreducible] storeColumn materialise

theorem fill_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q)
    (A D : Dense n) (arep : MatrixRep H a dim A) (drep : MatrixRep H d dim D) :
    MatrixRep (fill H large a d dim k fits room).heap (fill H large a d dim k fits room).value dim
      (NumericalBit.fill q A D k).value := by
  let col:=storeColumn H large a d dim k fits (show H.next+1<2^q by omega)
  have ext:=store_column_extension H large a d dim k fits (show H.next+1<2^q by omega)
  have cr:=store_column_rep H large a d dim k fits (show H.next+1<2^q by omega)
  have dr:=matrix_rep_extension ext d dim D drep
  have rep:=materialise_rep col.heap large dim (show col.heap.next+2*n+1<2^q by dsimp only [col];rw [store_column_next];omega)
    (replacement col.heap d col.value dim k)
  have same : (fun i j=>decodeWire (replacement col.heap d col.value dim k i j).value)=
      (fun i j=>if j=k then (NumericalBit.column q A D k i (NumericalBit.indices q n).value).value else entries D i j):=by
    funext i j
    rw [replacement_value col.heap d col.value dim D (fun i=>(column H a d dim k i).value) dr cr k i j]
    split
    · exact column_value H a d dim A D arep drep k i
    · rfl
  rw [same] at rep
  rw [reference_fill_formula]
  rw [fill.eq_def]
  dsimp only
  exact rep

theorem fill_extension {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    Extension H (fill H large a d dim k fits room).heap := by
  dsimp only [fill]
  exact extension_trans (store_column_extension H large a d dim k fits _)
    (materialise_extension _ large dim _ _)

theorem fill_next {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    (fill H large a d dim k fits room).heap.next=H.next+2*n+2 := by
  dsimp only [fill];rw [materialise_next,store_column_next];omega

theorem fill_words {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    (fill H large a d dim k fits room).heap.allocatedWords=H.allocatedWords+2*n+2+n*(2*n+6)+n+2 := by
  dsimp only [fill];rw [materialise_words,store_column_words]

theorem fill_charge_algebra (n F C M : Nat) (c : C≤(48*n*n+32*n+5)*F)
    (m : M≤2*n*n*(9*F)+(16*n*n+46*n+22)*F) : C+M+16*F≤200*(n+1)^2*F := by grind

theorem fill_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    (fill H large a d dim k fits room).bitOperations≤200*(n+1)^2*fee q := by
  let col:=storeColumn H large a d dim k fits (show H.next+1<2^q by omega)
  have cc:=store_column_cost H large a d dim k fits (show H.next+1<2^q by omega)
  have mc:=materialise_cost col.heap large dim (show col.heap.next+2*n+1<2^q by dsimp only [col];rw [store_column_next];omega)
    (replacement col.heap d col.value dim k) (9*fee q) (replacement_cost col.heap d col.value dim k)
  have result:=fill_charge_algebra n (fee q) col.bitOperations _ cc mc
  rw [fill.eq_def]
  dsimp only
  exact result

end RankedStore
end Ohlc
