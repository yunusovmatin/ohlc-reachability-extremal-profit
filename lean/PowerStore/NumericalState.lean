import PowerStore.Budget
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.PowerStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore RankedStore

def numericalNodes (n t : Nat) : Nat:=closureNodes n+resourceNodes n t
def numericalWords (n t : Nat) : Nat:=closureFootprint n+resourceWords n t

def NumericalSafe {q n : Nat} (H : Heap q) (a u : Word q) (dim : Dimension q n) (t : Nat) : Prop:=
 ∃M,MatrixValid H a dim M ∧ MatrixValid H u dim M ∧ (t+1)*(n*M+M+n*M)<2^q

theorem closure_margin (n t M cap : Nat) (data : (t+1)*(n*M+M+n*M)<cap) : (n+1)*M<cap := by
 have le:=Nat.mul_le_mul_right (n*M+M+n*M) (show 1≤t+1 by omega)
 simp only [Nat.one_mul] at le
 have wanted : (n+1)*M≤n*M+M+n*M:=by rw [Nat.add_mul,Nat.one_mul];omega
 exact Nat.lt_of_le_of_lt (Nat.le_trans wanted le) data

theorem numerical_closure_safe {q n : Nat} (H : Heap q) (a u : Word q) (dim : Dimension q n) (t : Nat)
 (safe : NumericalSafe H a u dim t) : ClosureSafe H a dim := by
 obtain ⟨M,av,uv,data⟩:=safe
 exact ⟨M,av,closure_margin n t M (2^q) data⟩

structure ClosureFacts {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a labels : Word q)
 (out : Action q (Word q)) : Prop where
 extended : Extension H out.heap
 next_le : out.heap.next≤H.next+closureNodes n
 words_le : out.heap.allocatedWords≤H.allocatedWords+closureFootprint n
 charged : out.bitOperations≤1024*(n+1)^3*fee q
 exact_value : ∀A,MatrixRep H a dim A→MatrixRep out.heap out.value dim
  (NumericalBit.closure q A (labelView H labels dim)).value

theorem closure_facts {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a labels : Word q)
 (room : H.next+closureNodes n<2^q) (safe : ClosureSafe H a dim) (live : labels.val<H.next) :
 ClosureFacts H large dim a labels (closureExec H large dim a labels room safe) := by
 obtain ⟨M,av,data⟩:=safe
 rw [closure_exec_eq H large dim a labels M av room data]
 let c:=closureCore H large dim a labels M av room data
 exact ⟨c.extended,c.next_le,c.words_le,c.charged,fun A ar=>closure_core_exact H large dim a labels M av room data live A ar⟩

theorem after_closure_safe {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (a u labels : Word q) (t : Nat)
 (safe : NumericalSafe H a u dim t) (room : H.next+closureNodes n<2^q) :
 ResourceSafe (closureExec H large dim a labels room (numerical_closure_safe H a u dim t safe)).heap
  (closureExec H large dim a labels room (numerical_closure_safe H a u dim t safe)).value u dim t := by
 obtain ⟨M,av,uv,data⟩:=safe
 have margin:=closure_margin n t M (2^q) data
 rw [closure_exec_eq H large dim a labels M av room margin]
 let c:=closureCore H large dim a labels M av room margin
 exact ⟨n*M,M,c.bounded,matrix_valid_extension c.extended u dim uv,data⟩

theorem numerical_closure_room (n t h cap : Nat) (room : h+numericalNodes n t<cap) : h+closureNodes n<cap := by
 dsimp only [numericalNodes] at room;omega

theorem numerical_resource_room (n t h k cap : Nat) (closed : k≤h+closureNodes n)
 (room : h+numericalNodes n t<cap) : k+resourceNodes n t<cap := by
 dsimp only [numericalNodes] at room;omega

theorem numerical_charge (n t F C R S : Nat)
 (c : C≤1024*(n+1)^3*F) (r : R≤4096*(n+1)^3*(binaryDepth t+1)*F) (s : S=6*F) :
 C+R+S+32*F≤8192*(n+1)^3*(binaryDepth t+1)*F := by
 have one:=Nat.one_le_pow 3 (n+1) (by omega)
 have depth : 1≤binaryDepth t+1:=by omega
 grind

structure NumericalResult {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) (t : Nat) where
 result : Action q Weight
 extended : Extension H result.heap
 next_le : result.heap.next≤H.next+numericalNodes n t
 words_le : result.heap.allocatedWords≤H.allocatedWords+numericalWords n t
 charged : result.bitOperations≤8192*(n+1)^3*(binaryDepth t+1)*fee q
end Ohlc.PowerStore
