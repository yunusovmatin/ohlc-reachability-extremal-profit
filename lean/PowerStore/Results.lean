import PowerStore.Identity
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

attribute [local irreducible] MatrixStore.product identityStored

structure ProductResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a b : Word q) where
 result : Action q (Word q)
 extended : Extension H result.heap
 next_eq : result.heap.next=H.next+stride n
 words_eq : result.heap.allocatedWords=H.allocatedWords+footprint n
 bounded : ∀r s,MatrixValid H a dim r→MatrixValid H b dim s→MatrixValid result.heap result.value dim (r+s)
 charged : result.bitOperations≤200*(n+1)^3*fee q

def productStage {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a b : Word q)
 (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) : ProductResult H large dim a b :=
 ⟨product H large a b dim room fits,product_extension H large a b dim room fits,
  product_next H large a b dim room fits,by
   rw [product_words];dsimp only [footprint];omega,
  fun _ _ av bv=>valid_product H large a b dim av bv room fits,product_cost H large a b dim room fits⟩

theorem product_stage_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a b : Word q)
 (room : H.next+2*n+1<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
 (productStage H large dim a b room fits).result=product H large a b dim room fits:=rfl

structure PowerResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q) (t : Nat) where
 result : Action q (Word q)
 extended : Extension H result.heap
 next_le : result.heap.next≤H.next+powerNodes n t
 words_le : result.heap.allocatedWords≤H.allocatedWords+powerWords n t
 bounded : ∀M,MatrixValid H a dim M→MatrixValid result.heap result.value dim (t*M)
 charged : result.bitOperations≤1024*(n+1)^3*(binaryDepth t+1)*fee q

theorem base_charge (n F C : Nat) (h : C≤100*(n+1)^2*F) : C+8*F≤1024*(n+1)^3*(0+1)*F := by
 have inc : (n+1)^2≤(n+1)^3:=Nat.pow_le_pow_right (by omega) (by decide)
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 grind

def powerEmpty {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q)
 (room : H.next+powerNodes n 0<2^q) : PowerResult H large dim a 0 := by
 have r : H.next+2*n+1<2^q:=by simpa only [powerNodes,depth_zero,Nat.one_mul,stride,Nat.add_assoc] using room
 let initial:=identityStored H large dim r
 let result : Action q (Word q):=⟨initial.value,initial.heap,initial.bitOperations+8*fee q⟩
 refine ⟨result,identity_extension H large dim r,?_,?_,?_,?_⟩
 · change initial.heap.next≤H.next+powerNodes n 0
   rw [identity_next,powerNodes,depth_zero,Nat.one_mul]
   exact Nat.le_refl _
 · change initial.heap.allocatedWords≤H.allocatedWords+powerWords n 0
   rw [identity_words,powerWords,matrixCount,binary_depth_zero];simp
 · intro M _
   simpa only [Nat.zero_mul] using identity_valid H large dim r
 · have h:=base_charge n (fee q) _ (identity_cost H large dim r)
   simpa only [binary_depth_zero] using h

theorem power_empty_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q)
 (room : H.next+powerNodes n 0<2^q) (r : H.next+2*n+1<2^q) :
 (powerEmpty H large dim a room).result=
 ⟨(identityStored H large dim r).value,(identityStored H large dim r).heap,
 (identityStored H large dim r).bitOperations+8*fee q⟩:=rfl
def zeroResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q)
 (t : Nat) (zero : t=0) (room : H.next+powerNodes n t<2^q) : PowerResult H large dim a t := by
 let z:=powerEmpty H large dim a (by simpa only [zero] using room)
 refine ⟨z.result,z.extended,?_,?_,?_,?_⟩
 · simpa only [zero] using z.next_le
 · simpa only [zero] using z.words_le
 · intro M av;simpa only [zero] using z.bounded M av
 · simpa only [zero] using z.charged

theorem zero_result {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a : Word q)
 (t : Nat) (zero : t=0) (room : H.next+powerNodes n t<2^q) :
 (zeroResult H large dim a t zero room).result=(powerEmpty H large dim a (by simpa only [zero] using room)).result:=rfl
end Ohlc.PowerStore
