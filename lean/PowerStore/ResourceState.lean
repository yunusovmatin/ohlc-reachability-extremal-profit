import PowerStore.PowerRoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

def resourceNodes (n t : Nat) : Nat:=(matrixCount t+2)*stride n
def resourceWords (n t : Nat) : Nat:=(matrixCount t+2)*footprint n

def ResourceSafe {q n : Nat} (H : Heap q) (z u : Word q) (dim : Dimension q n) (t : Nat) : Prop:=
 ∃r s,MatrixValid H z dim r ∧ MatrixValid H u dim s ∧ (t+1)*(r+s+r)<2^q

theorem resource_first_room (n t h cap : Nat) (room : h+resourceNodes n t<cap) : h+2*n+1<cap := by
 have pos : 1≤matrixCount t+2:=by omega
 have le:=Nat.mul_le_mul_right (stride n) pos
 simp only [Nat.one_mul] at le
 dsimp only [resourceNodes,stride] at room le;omega

theorem resource_second_room (n t h k cap : Nat) (eq : k=h+stride n)
 (room : h+resourceNodes n t<cap) : k+2*n+1<cap := by
 dsimp only [resourceNodes,stride] at eq room
 rw [Nat.add_mul] at room;omega

theorem resource_power_room (n t h k l cap : Nat) (eq : k=h+stride n) (eq2 : l=k+stride n)
 (room : h+resourceNodes n t<cap) : l+powerNodes n t<cap := by
 dsimp only [resourceNodes,powerNodes] at room ⊢
 rw [Nat.add_mul] at room;omega

theorem resource_left_fits {q n : Nat} (H : Heap q) (z u : Word q) (dim : Dimension q n) (t : Nat)
 (safe : ResourceSafe H z u dim t) : ∀i j,Fits q (dot H z u dim i j n (Nat.le_refl _)).value := by
 obtain ⟨r,s,zv,uv,data⟩:=safe
 have le:=Nat.mul_le_mul_right (r+s+r) (show 1≤t+1 by omega)
 simp only [Nat.one_mul] at le
 exact valid_product_fits H z u dim zv uv (by omega)

theorem resource_block_fits {q n : Nat} (H : Heap q) (large : 12<2^q) (z u : Word q) (dim : Dimension q n) (t : Nat)
 (safe : ResourceSafe H z u dim t) (left : ProductResult H large dim z u) :
 ∀i j,Fits q (dot left.result.heap left.result.value z dim i j n (Nat.le_refl _)).value := by
 obtain ⟨r,s,zv,uv,data⟩:=safe
 have lv:=left.bounded r s zv uv
 have ze:=matrix_valid_extension left.extended z dim zv
 have le:=Nat.mul_le_mul_right (r+s+r) (show 1≤t+1 by omega)
 simp only [Nat.one_mul] at le
 exact valid_product_fits left.result.heap left.result.value z dim lv ze (by omega)

theorem resource_power_safe {q n : Nat} (H : Heap q) (large : 12<2^q) (z u : Word q) (dim : Dimension q n) (t : Nat)
 (safe : ResourceSafe H z u dim t) (left : ProductResult H large dim z u)
 (block : ProductResult left.result.heap large dim left.result.value z) :
 Safe block.result.heap block.result.value dim t := by
 obtain ⟨r,s,zv,uv,data⟩:=safe
 exact ⟨r+s+r,block.bounded (r+s) r (left.bounded r s zv uv)
  (matrix_valid_extension left.extended z dim zv),data⟩

structure ResourceResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (t : Nat) where
 result : Action q (Word q)
 extended : Extension H result.heap
 next_le : result.heap.next≤H.next+resourceNodes n t
 words_le : result.heap.allocatedWords≤H.allocatedWords+resourceWords n t
 charged : result.bitOperations≤4096*(n+1)^3*(binaryDepth t+1)*fee q

theorem resource_charge (n t F L B P : Nat)
 (l : L≤200*(n+1)^3*F) (b : B≤200*(n+1)^3*F)
 (p : P≤1024*(n+1)^3*(binaryDepth t+1)*F) :
 L+B+P+24*F≤4096*(n+1)^3*(binaryDepth t+1)*F := by
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 have depth : 1≤binaryDepth t+1:=by omega
 grind

def resourceEmpty {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z : Word q) (t : Nat) : ResourceResult H large dim t := by
 refine ⟨⟨z,H,8*fee q⟩,extension_refl H,by change H.next≤H.next+resourceNodes n t;omega,
  by change H.allocatedWords≤H.allocatedWords+resourceWords n t;omega,?_⟩
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 have depth : 1≤binaryDepth t+1:=by omega
 change 8*fee q≤4096*(n+1)^3*(binaryDepth t+1)*fee q
 exact Nat.mul_le_mul_right (fee q) (by grind)

def resourceFinish {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z u : Word q) (t : Nat)
 (left : ProductResult H large dim z u) (block : ProductResult left.result.heap large dim left.result.value z)
 (power : PowerResult block.result.heap large dim block.result.value t) : ResourceResult H large dim t := by
 let result : Action q (Word q):=⟨power.result.value,power.result.heap,
  left.result.bitOperations+block.result.bitOperations+power.result.bitOperations+24*fee q⟩
 refine ⟨result,extension_trans (extension_trans left.extended block.extended) power.extended,?_,?_,?_⟩
 · have l:=left.next_eq;have b:=block.next_eq;have p:=power.next_le
   change power.result.heap.next≤H.next+resourceNodes n t
   dsimp only [resourceNodes,powerNodes] at *
   rw [Nat.add_mul];omega
 · have l:=left.words_eq;have b:=block.words_eq;have p:=power.words_le
   change power.result.heap.allocatedWords≤H.allocatedWords+resourceWords n t
   dsimp only [resourceWords,powerWords] at *
   rw [Nat.add_mul];omega
 · exact resource_charge n t (fee q) _ _ _ left.charged block.charged power.charged

theorem resource_empty_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z : Word q) (t : Nat) :
 (resourceEmpty H large dim z t).result=⟨z,H,8*fee q⟩:=rfl

theorem resource_finish_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (z u : Word q) (t : Nat)
 (left : ProductResult H large dim z u) (block : ProductResult left.result.heap large dim left.result.value z)
 (power : PowerResult block.result.heap large dim block.result.value t) :
 (resourceFinish H large dim z u t left block power).result=
 ⟨power.result.value,power.result.heap,left.result.bitOperations+block.result.bitOperations+power.result.bitOperations+24*fee q⟩:=rfl
end Ohlc.PowerStore
