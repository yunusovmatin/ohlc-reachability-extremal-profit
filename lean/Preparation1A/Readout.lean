import Milestone1

set_option autoImplicit false
namespace Ohlc
namespace Preparation1A
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

theorem small_fee (I : Instance) (b : Nat) :
    NumericalBit.cellFee (globalWidth I b)≤1000000*(combinedWidth I b)^2 := by
  have h : globalWidth I b+1≤81*combinedWidth I b:=NumericalBit.width_linear I b
  have sq:=Nat.pow_le_pow_left h 2
  have lift:=Nat.mul_le_mul_left 128 sq
  rw [Nat.mul_pow] at lift
  change 128*(globalWidth I b+1)^2≤_ 
  try simp only [Nat.mul_assoc] at lift ⊢
  omega

def readMatrix {q n : Nat} (H : Heap q) (ptr : Word q) (dim : Dimension q n) : BitWork (Dense n) :=
  NumericalBit.matrix q (fun i j=>readCell H ptr dim i j)

theorem read_matrix_value {q n : Nat} (H : Heap q) (ptr : Word q) (dim : Dimension q n)
    (D : Dense n) (rep : MatrixRep H ptr dim D) : (readMatrix H ptr dim).value=D := by
  rw [readMatrix,NumericalBit.matrix_value]
  have point : (fun i j=>(readCell H ptr dim i j).value)=entries D:=by
    funext i j; exact read_cell_value H ptr dim D rep i j
  rw [point,tabulate_entries]

theorem matrix_counter_arithmetic (n u v S : Nat)
    (hu : u≤16000000*S) (hv : v≤1000000*S) :
    n*(n*(5*u))+(7*n*n+15*n+8)*v≤120000000*(n+1)^2*S := by
  have a:=Nat.mul_le_mul_left (n*n*5) hu
  have b:=Nat.mul_le_mul_left (7*n*n+15*n+8) hv
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm n 16000000,Nat.mul_left_comm n 1000000,
    Nat.mul_left_comm n 5,Nat.mul_left_comm n 7,Nat.mul_left_comm n 15,Nat.reduceMul] at *
  omega

theorem read_matrix_bound (I : Instance) (b : Nat) {n : Nat}
    (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b))
    (dim : Dimension (globalWidth I b) n) (D : Dense n) (rep : MatrixRep H ptr dim D)
    (widths : ∀i j,wordWidth (entries D i j)≤globalWidth I b) :
    (readMatrix H ptr dim).bitOperations≤120000000*(n+1)^2*(combinedWidth I b)^2 := by
  have h:=NumericalBit.matrix_bound (globalWidth I b) (5*fee (globalWidth I b))
    (fun i j=>readCell H ptr dim i j)
    (fun i j=>by rw [read_cell_cost]; exact Nat.le_refl _)
    (fun i j=>by rw [read_cell_value H ptr dim D rep]; exact widths i j)
  exact Nat.le_trans h (matrix_counter_arithmetic n _ _ _ (global_fee_linear I b) (small_fee I b))

def readRanks {q : Nat} (H : Heap q) (ptr : Word q) (n : Nat) (space : n+2<2^q) : BitWork (Vector Nat n) :=
  let indices:=NumericalBit.indices q n
  let values:=NumericalBit.collect q natWidth (fun i : Fin n=>
    let cell:=readWord H ptr ⟨i.val+2,by have h:=i.isLt; omega⟩
    (⟨cell.value.val,cell.bitOperations+NumericalBit.cellFee q⟩ : BitWork Nat)) indices.value
  let buffer:=NumericalBit.pack q natWidth values.value
  let result : Vector Nat n:=⟨buffer.value,by
    change (NumericalBit.pack q natWidth (NumericalBit.collect q natWidth _ indices.value).value).value.size=n
    rw [NumericalBit.pack_value,List.size_toArray,NumericalBit.collect_length,NumericalBit.indices_length]⟩
  ⟨result,indices.bitOperations+values.bitOperations+buffer.bitOperations+NumericalBit.cellFee q⟩

theorem read_ranks_value {q : Nat} (H : Heap q) (ptr : Word q) (n : Nat) (space : n+2<2^q) :
    (readRanks H ptr n space).value=packedRankValue H ptr n space := by
  apply Vector.ext
  intro i hi
  simp [readRanks,NumericalBit.pack_value,NumericalBit.collect_value,NumericalBit.indices_value,
    readWord,packedRankValue]

theorem ranks_counter_arithmetic (n u v S : Nat)
    (hu : u≤16000000*S) (hv : v≤1000000*S) :
    (n+1)*v+(n*(u+v+2*v)+v)+(5*n+5)*v+v≤30000000*(n+1)*S := by
  have a:=Nat.mul_le_mul_left n hu
  have b:=Nat.mul_le_mul_left (9*n+8) hv
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at *
  simp only [Nat.mul_left_comm n 16000000,Nat.mul_left_comm n 1000000,Nat.mul_left_comm n 2] at *
  omega

theorem read_ranks_bound (I : Instance) (b : Nat) (H : Heap (globalWidth I b))
    (ptr : Word (globalWidth I b)) (n : Nat) (space : n+2<2^(globalWidth I b)) :
    (readRanks H ptr n space).bitOperations≤30000000*(n+1)*(combinedWidth I b)^2 := by
  let q:=globalWidth I b
  let f : Fin n→BitWork Nat:=fun i=>
    let cell:=readWord H ptr ⟨i.val+2,by have h:=i.isLt; omega⟩
    ⟨cell.value.val,cell.bitOperations+NumericalBit.cellFee q⟩
  have width : ∀i,natWidth (f i).value≤q:=fun i=>word_width (global_width_positive I b) _
  have cells:=NumericalBit.collect_bound q (fee q+NumericalBit.cellFee q) natWidth f
    (NumericalBit.indices q n).value (fun _ _=>Nat.le_refl _) (fun i _=>width i)
  have copied:=NumericalBit.pack_bound q natWidth
    (NumericalBit.collect q natWidth f (NumericalBit.indices q n).value).value (by
      intro x hx
      rw [NumericalBit.collect_value] at hx
      obtain ⟨i,_,rfl⟩:=List.mem_map.mp hx
      exact width i)
  rw [NumericalBit.collect_length,NumericalBit.indices_length] at copied
  rw [NumericalBit.indices_length] at cells
  have combined:=ranks_counter_arithmetic n (fee q) (NumericalBit.cellFee q) _
    (global_fee_linear I b) (small_fee I b)
  change (n+1)*NumericalBit.cellFee q+
    (NumericalBit.collect q natWidth f (NumericalBit.indices q n).value).bitOperations+
    (NumericalBit.pack q natWidth (NumericalBit.collect q natWidth f (NumericalBit.indices q n).value).value).bitOperations+NumericalBit.cellFee q≤_
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.mul_assoc] at cells copied combined ⊢
  omega

end Preparation1A
end Ohlc
