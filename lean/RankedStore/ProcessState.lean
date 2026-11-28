import RankedStore.Fill

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore

def MatrixValid {q n : Nat} (H : Heap q) (ref : Word q) (dim : Dimension q n) (bound : Nat) : Prop:=
  ∃D : Dense n,MatrixRep H ref dim D ∧ MatrixBound bound D

theorem valid_index_extension {q n m : Nat} {H J : Heap q} (ext : Extension H J) (large : 12<2^q)
    (dim : Dimension q n) (ptr : Word q) (source : Valid H large dim ptr m) : Valid J large dim ptr m := by
  obtain ⟨xs,len,rep⟩:=source
  exact ⟨xs,len,index_extension ext large dim ptr xs rep⟩

theorem matrix_valid_extension {q n M : Nat} {H J : Heap q} (ext : Extension H J) (ref : Word q)
    (dim : Dimension q n) (valid : MatrixValid H ref dim M) : MatrixValid J ref dim M := by
  obtain ⟨A,rep,bound⟩:=valid
  exact ⟨A,matrix_rep_extension ext ref dim A rep,bound⟩

theorem matrix_valid_fill_fits {q n M r : Nat} (H : Heap q) (a d : Word q) (dim : Dimension q n)
    (av : MatrixValid H a dim M) (dv : MatrixValid H d dim r) (small : r+M<2^q) (k : Fin n) :
    ∀i,Fits q (column H a d dim k i).value := by
  obtain ⟨A,ar,ab⟩:=av
  obtain ⟨D,dr,db⟩:=dv
  exact column_fits H a d dim A D ar dr ab db small k

theorem matrix_valid_fill {q n M r : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n)
    (av : MatrixValid H a dim M) (dv : MatrixValid H d dim r) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    MatrixValid (fill H large a d dim k fits room).heap (fill H large a d dim k fits room).value dim (r+M) := by
  obtain ⟨A,ar,ab⟩:=av
  obtain ⟨D,dr,db⟩:=dv
  have bounded:=Bit.fill_bounded A D ab db k
  rw [←NumericalBit.fill_value q A D k] at bounded
  exact ⟨(NumericalBit.fill q A D k).value,fill_rep H large a d dim k fits room A D ar dr,bounded⟩

def fillStride (n : Nat) : Nat:=2*n+2

def fillFootprint (n : Nat) : Nat:=2*n+2+n*(2*n+6)+n+2

theorem fill_step_next {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    (fill H large a d dim k fits room).heap.next=H.next+fillStride n := by
  rw [fill_next];dsimp only [fillStride];omega

theorem fill_step_words {q n : Nat} (H : Heap q) (large : 12<2^q) (a d : Word q) (dim : Dimension q n) (k : Fin n)
    (fits : ∀i,Fits q (column H a d dim k i).value) (room : H.next+2*n+2<2^q) :
    (fill H large a d dim k fits room).heap.allocatedWords=H.allocatedWords+fillFootprint n := by
  rw [fill_words];simp only [fillFootprint,Nat.add_assoc]

structure ProcessResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m M r : Nat) where
  result : Action q (Word q)
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+m*fillStride n
  words_eq : result.heap.allocatedWords=H.allocatedWords+m*fillFootprint n
  bounded : MatrixValid result.heap result.value dim (r+m*M)
  charged : result.bitOperations≤256*(m+1)*(n+1)^2*fee q

def processEmpty {q n M r : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (d : Word q) (dv : MatrixValid H d dim r) : ProcessResult H large dim 0 M r :=
  ⟨⟨d,H,fee q⟩,extension_refl H,by change H.next=H.next+0*fillStride n;omega,
    by change H.allocatedWords=H.allocatedWords+0*fillFootprint n;omega,
    by simpa only [Nat.zero_mul,Nat.add_zero] using dv,
    by
      change fee q≤256*(0+1)*(n+1)^2*fee q
      have one : 1≤(n+1)^2:=Nat.one_le_pow _ _ (by omega)
      have h:=Nat.mul_le_mul_right (fee q) (show 1≤256*(0+1)*(n+1)^2 by omega)
      simpa only [Nat.one_mul] using h⟩

theorem process_charge_join (n m F R S : Nat)
    (r : R≤200*(n+1)^2*F) (s : S≤256*(m+1)*(n+1)^2*F) :
    10*F+R+S+12*F≤256*(m+2)*(n+1)^2*F := by grind

def processJoin {q n M r : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (step : Action q (Word q)) (stepExt : Extension H step.heap)
    (stepNext : step.heap.next=H.next+fillStride n)
    (stepWords : step.heap.allocatedWords=H.allocatedWords+fillFootprint n)
    (stepCost : step.bitOperations≤200*(n+1)^2*fee q)
    (tail : ProcessResult step.heap large dim m M (r+M))
    (readCost : Nat) (readCharge : readCost=10*fee q) : ProcessResult H large dim (m+1) M r := by
  let result : Action q (Word q):=⟨tail.result.value,tail.result.heap,
    readCost+step.bitOperations+tail.result.bitOperations+12*fee q⟩
  refine ⟨result,extension_trans stepExt tail.extended,?_,?_,?_,?_⟩
  · change tail.result.heap.next=H.next+(m+1)*fillStride n
    rw [tail.next_eq,stepNext]
    simp only [Nat.add_mul,Nat.one_mul];omega
  · change tail.result.heap.allocatedWords=H.allocatedWords+(m+1)*fillFootprint n
    rw [tail.words_eq,stepWords]
    simp only [Nat.add_mul,Nat.one_mul];omega
  · have bounded:=tail.bounded
    have eq : (r+M)+m*M=r+(m+1)*M:=by simp only [Nat.add_mul,Nat.one_mul];omega
    rw [eq] at bounded
    exact bounded
  · have charge:=process_charge_join n m (fee q) step.bitOperations tail.result.bitOperations stepCost tail.charged
    change readCost+step.bitOperations+tail.result.bitOperations+12*fee q≤_
    rw [readCharge]
    simpa only [Nat.add_assoc] using charge

theorem process_join_result {q n M r : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (m : Nat)
    (step : Action q (Word q)) (stepExt : Extension H step.heap)
    (stepNext : step.heap.next=H.next+fillStride n)
    (stepWords : step.heap.allocatedWords=H.allocatedWords+fillFootprint n)
    (stepCost : step.bitOperations≤200*(n+1)^2*fee q)
    (tail : ProcessResult step.heap large dim m M (r+M))
    (readCost : Nat) (readCharge : readCost=10*fee q) :
    (processJoin H large dim m step stepExt stepNext stepWords stepCost tail readCost readCharge).result=
      ⟨tail.result.value,tail.result.heap,readCost+step.bitOperations+tail.result.bitOperations+12*fee q⟩:=rfl

theorem process_first_margin (r m M : Nat) : r+M≤r+(m+2)*M := by
  have h:=Nat.mul_le_mul_right M (show 1≤m+2 by omega)
  simp only [Nat.one_mul] at h
  omega

theorem process_margin_step (r m M : Nat) : (r+M)+(m+1)*M=r+((m+1)+1)*M := by
  simp only [Nat.add_mul,Nat.one_mul];omega

theorem process_head_room (n m cursor cap : Nat) (room : cursor+(m+1)*fillStride n<cap) :
    cursor+2*n+2<cap := by
  have h:=Nat.mul_le_mul_right (fillStride n) (show 1≤m+1 by omega)
  simp only [Nat.one_mul] at h
  dsimp only [fillStride] at h room
  omega

end RankedStore
end Ohlc
