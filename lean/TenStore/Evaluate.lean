import TenStore.Assemble
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
namespace Ohlc.TenStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation RankedStore PowerStore

def directorySpace (I : Instance) (b : Nat) : 22<2^(globalWidth I b) := by
 have size : 5≤globalWidth I b:=by dsimp only [globalWidth];omega
 have h:=Nat.pow_le_pow_right (by decide : 0<2) size
 change 32≤2^(globalWidth I b) at h;omega

def outputRoom (I : Instance) (b : Nat) (refs : Ten (Word (globalWidth I b))) :
 (storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) refs (by
   have h:=directorySpace I b;change 1+1<2^(globalWidth I b);omega)).heap.next+1<2^(globalWidth I b) := by
 rw [directory_next]
 have h:=directorySpace I b
 change (1+1)+1<2^(globalWidth I b);omega

def initialRoom (I : Instance) (b : Nat) : (emptyHeap (globalWidth I b)).next+1<2^(globalWidth I b) := by
 have h:=directorySpace I b;change 1+1<2^(globalWidth I b);omega

def loadedSafe (I : Instance) (b : Nat) (fit : InputFits I b) :
 let qs:=runTen I b fit
 let d:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory d.heap (directorySpace I b) d.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 ∀i,Fits (globalWidth I b) (get (loadTen qs.heaps d.heap (global_large I b) (directorySpace I b) d.value valid).value i) := by
 let qs:=runTen I b fit
 let d:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory d.heap (directorySpace I b) d.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 have v := load_ten_value qs.heaps d.heap (global_large I b) (directorySpace I b) d.value valid
  qs.refs (directory_rep _ _ _ _) (expected I) (run_ten_rep I b fit)
 dsimp only
 rw [v]
 exact run_ten_fits I b fit

structure Evaluation (q : Nat) where
 queries : QueryBundle q
 output : Heap q
 directory : Word q
 result : Word q
 value : Scatter.Results
 bitOperations : Nat

attribute [local irreducible] storeDirectory assemble readResults

def evaluate (I : Instance) (b : Nat) (fit : InputFits I b) : Evaluation (globalWidth I b):=
 let qs:=runTen I b fit
 let dir:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory dir.heap (directorySpace I b) dir.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 let result:=assemble qs.heaps dir.heap (global_large I b) (directorySpace I b) dir.value valid
  (loadedSafe I b fit) (outputRoom I b qs.refs)
 let read:=readResults result.heap (global_large I b) result.value
 ⟨qs,result.heap,dir.value,result.value,read.value,
  qs.bitOperations+dir.bitOperations+result.bitOperations+read.bitOperations+128*fee (globalWidth I b)⟩

theorem evaluate_rep (I : Instance) (b : Nat) (fit : InputFits I b) :
 ResultsRep (evaluate I b fit).output (global_large I b) (evaluate I b fit).result (Preparation.evaluate I) := by
 let qs:=runTen I b fit
 let dir:=storeDirectory (emptyHeap (globalWidth I b)) (directorySpace I b) qs.refs (initialRoom I b)
 let valid : ValidDirectory dir.heap (directorySpace I b) dir.value:=⟨qs.refs,directory_rep _ _ _ _⟩
 have rep:=assemble_rep qs.heaps dir.heap (global_large I b) (directorySpace I b) dir.value valid
  (loadedSafe I b fit) (outputRoom I b qs.refs) qs.refs (directory_rep _ _ _ _) (expected I) (run_ten_rep I b fit)
 rw [assembled_expected] at rep
 rw [evaluate.eq_def]
 exact rep

theorem evaluate_value (I : Instance) (b : Nat) (fit : InputFits I b) : (evaluate I b fit).value=Preparation.evaluate I := by
 have rep:=evaluate_rep I b fit
 rw [evaluate.eq_def]
 exact read_results_value _ _ _ _ rep

theorem output_next (I : Instance) (b : Nat) (fit : InputFits I b) : (evaluate I b fit).output.next=3 := by
 rw [evaluate.eq_def]
 dsimp only
 rw [assemble_next,directory_next]
 rfl

theorem output_words (I : Instance) (b : Nat) (fit : InputFits I b) : (evaluate I b fit).output.allocatedWords=33 := by
 rw [evaluate.eq_def]
 dsimp only
 rw [assemble_words,directory_words]
 rfl

theorem evaluate_query_heaps (I : Instance) (b : Nat) (fit : InputFits I b) :
 (evaluate I b fit).queries=runTen I b fit := rfl
end Ohlc.TenStore
