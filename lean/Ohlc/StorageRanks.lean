import Ohlc.StorageUpdate

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

/-- Read-only input-tape scan of the existing list. No rank is regenerated. -/
def scanRanks {q : Nat} (xs : List Nat) (fit : ∀x∈xs,x<2^q) (i : Nat) (valid : i<xs.length) : BitWork (Word q) :=
  match xs,i with
  | [],_ => False.elim (by simpa using valid)
  | x::_,0 => ⟨⟨x,fit x List.mem_cons_self⟩,2*fee q⟩
  | x::xs,i+1 =>
      let tail := scanRanks xs (fun y hy => fit y (List.mem_cons_of_mem x hy)) i (by simpa using valid)
      ⟨tail.value,tail.bitOperations+2*fee q⟩

theorem scan_ranks_value {q : Nat} (xs : List Nat) (fit : ∀x∈xs,x<2^q) (i : Nat) (valid : i<xs.length) :
    (scanRanks xs fit i valid).value.val=xs[i] := by
  induction xs generalizing i with
  | nil => exact False.elim (by simpa using valid)
  | cons x xs ih => cases i <;> simp only [scanRanks,ih,List.getElem_cons_zero,List.getElem_cons_succ]

theorem scan_ranks_cost {q : Nat} (xs : List Nat) (fit : ∀x∈xs,x<2^q) (i : Nat) (valid : i<xs.length) :
    (scanRanks xs fit i valid).bitOperations=2*(i+1)*fee q := by
  induction xs generalizing i with
  | nil => exact False.elim (by simpa using valid)
  | cons x xs ih => cases i <;> simp only [scanRanks,ih] <;> simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] <;> omega

def storeRanks {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨3,by omega⟩ xs.length space room (fun i => scanRanks xs fit i.val i.isLt)

structure RankRep {q : Nat} (H : Heap q) (p : Word q) (xs : List Nat) (space : xs.length+2<2^q) (kind : Nat) : Prop where
  live : p.val<H.next
  tag : (H.memory p (zeroWord q)).val=kind
  length : (H.memory p ⟨1,by omega⟩).val=xs.length
  contents : ∀i : Fin xs.length,(H.memory p ⟨i.val+2,by have h := i.isLt; omega⟩).val=xs[i.val]

theorem store_ranks_rep {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+1<2^q) :
    RankRep (storeRanks H large xs fit space room).heap (storeRanks H large xs fit space room).value xs space 3 := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [storeRanks]; rw [allocate_id,allocate_next]; omega
  · dsimp only [storeRanks]; rw [allocate_tag]
  · exact allocate_length _ _ _ _ _ _
  · intro i
    dsimp only [storeRanks]
    rw [allocate_payload]
    exact scan_ranks_value xs fit i.val i.isLt

def packStoredRanks {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (n : Nat)
    (space : n+2<2^q) (room : H.next+1<2^q) : Action q (Word q) :=
  allocate H ⟨4,large⟩ n space room (fun i => readWord H p ⟨i.val+2,by have h := i.isLt; omega⟩)

theorem pack_stored_ranks_rep {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (xs : List Nat)
    (space : xs.length+2<2^q) (room : H.next+1<2^q) (rep : RankRep H p xs space 3) :
    RankRep (packStoredRanks H large p xs.length space room).heap
      (packStoredRanks H large p xs.length space room).value xs space 4 := by
  refine ⟨?_,?_,?_,?_⟩
  · dsimp only [packStoredRanks]; rw [allocate_id,allocate_next]; omega
  · dsimp only [packStoredRanks]; rw [allocate_tag]
  · exact allocate_length _ _ _ _ _ _
  · intro i
    dsimp only [packStoredRanks]
    rw [allocate_payload]
    exact rep.contents i

theorem pack_stored_ranks_cost {q : Nat} (H : Heap q) (large : 4<2^q) (p : Word q) (n : Nat)
    (space : n+2<2^q) (room : H.next+1<2^q) :
    (packStoredRanks H large p n space room).bitOperations≤(3*n+5)*fee q := by
  have bound := allocate_cost H ⟨4,large⟩ n space room
    (fun i => readWord H p ⟨i.val+2,by have h := i.isLt; omega⟩) (fee q) (fun _ => Nat.le_refl _)
  dsimp only [packStoredRanks]
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 2 (fee q)] at bound ⊢
  omega

def packedRankValue {q : Nat} (H : Heap q) (p : Word q) (n : Nat) (space : n+2<2^q) : Vector Nat n :=
  Vector.ofFn (fun i => (H.memory p ⟨i.val+2,by have h := i.isLt; omega⟩).val)

theorem packed_ranks_value {q : Nat} (H : Heap q) (p : Word q) (vs : List Vertex) (xs : List Nat)
    (length : xs.length=vs.length) (space : xs.length+2<2^q) (rep : RankRep H p xs space 4) :
    packedRankValue H p xs.length space=Vector.cast length.symm (GraphBit.packRanks vs xs length) := by
  apply Vector.ext
  intro i hi
  have point := rep.contents ⟨i,hi⟩
  simpa [packedRankValue,GraphBit.packRanks] using point

/-- Adapter serialises the existing read-only list, then packs it. Its input
    scan is deliberately quadratic and charged; no rank computation is repeated. -/
def packRanks {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+2<2^q) : Action q (Word q) :=
  let input := storeRanks H large xs fit space (by omega)
  let output := packStoredRanks input.heap large input.value xs.length space
    (by dsimp only [input,storeRanks]; rw [allocate_next]; omega)
  ⟨output.value,output.heap,input.bitOperations+output.bitOperations+4*fee q⟩

theorem pack_ranks_rep {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+2<2^q) :
    RankRep (packRanks H large xs fit space room).heap (packRanks H large xs fit space room).value xs space 4 := by
  dsimp only [packRanks]
  apply pack_stored_ranks_rep
  exact store_ranks_rep H large xs fit space _

theorem pack_ranks_words {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+2<2^q) :
    (packRanks H large xs fit space room).heap.allocatedWords=H.allocatedWords+2*xs.length+4 := by
  dsimp only [packRanks,packStoredRanks,storeRanks]
  rw [allocate_words,allocate_words]
  omega

theorem pack_ranks_cost {q : Nat} (H : Heap q) (large : 4<2^q) (xs : List Nat) (fit : ∀x∈xs,x<2^q)
    (space : xs.length+2<2^q) (room : H.next+2<2^q) :
    (packRanks H large xs fit space room).bitOperations≤20*(xs.length+1)^2*fee q := by
  have source := allocate_cost H ⟨3,by omega⟩ xs.length space (show H.next+1<2^q by omega)
    (fun i => scanRanks xs fit i.val i.isLt) (2*xs.length*fee q) (by
      intro i
      rw [scan_ranks_cost]
      have h := i.isLt
      exact Nat.mul_le_mul_right (fee q) (by omega))
  have destination := pack_stored_ranks_cost (storeRanks H large xs fit space (by omega)).heap large
    (storeRanks H large xs fit space (by omega)).value xs.length space
    (by dsimp only [storeRanks]; rw [allocate_next]; omega)
  dsimp only [storeRanks] at destination
  dsimp only [packRanks,storeRanks] at source ⊢
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_one,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,
    Nat.mul_left_comm xs.length 2 (fee q),Nat.mul_left_comm xs.length 2 (xs.length*fee q)] at source destination ⊢
  omega

end Storage
end Ohlc
