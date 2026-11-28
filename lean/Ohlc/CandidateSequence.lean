import Ohlc.IntegrationRoot
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

/-- Pure specification, excluded from the producing runtime. -/
def lives (xs : List Int) : List Live := .waiting::xs.map Live.active
def firsts (xs : List Int) (i : Nat) (l : Live) : List Code :=
  .noStop i l::xs.flatMap (fun f=>[.firstLoss i l f,.firstDisable i l f])
def sources (xs : List Int) (i : Nat) : List Code := (lives xs).flatMap (firsts xs i)
def repeats (xs : List Int) (i : Nat) : List Code := xs.flatMap (fun f=>
  [.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f])
def candle (xs : List Int) (i : Nat) : List Code := sources xs i++(repeats xs i++[.finishWaiting i])
def sequence (n : Nat) (xs : List Int) (c : Component) : List Code :=
  (List.range n).flatMap (candle xs)++(lives xs).map Code.marking++(if mayPad c then [.padding c.terminal] else [])

def innerSize (r : Nat) : Nat := 1+2*r
def sourceSize (r : Nat) : Nat := (r+1)*innerSize r
def candleSize (r : Nat) : Nat := sourceSize r+6*r+1
def totalSize (n r : Nat) (c : Component) : Nat := n*candleSize r+(r+1)+(if mayPad c then 1 else 0)

theorem sequence_reference (I : Instance) (C : Cache I) (c : Component) :
    sequence C.size C.critical c=(candidatesBits I C c).value := by
  rw [candidates_bits_value,candidates_work_value]
  rfl

theorem firsts_length (xs : List Int) (i : Nat) (l : Live) : (firsts xs i l).length=innerSize xs.length := by
  have h:=Weighted.flat_length xs (fun f=>[Code.firstLoss i l f,.firstDisable i l f]) 2 (by intro f hf; rfl)
  simp only [firsts,List.length_cons,h,innerSize]; omega

theorem sources_length (xs : List Int) (i : Nat) : (sources xs i).length=sourceSize xs.length := by
  have h:=Weighted.flat_length (lives xs) (firsts xs i) (innerSize xs.length) (fun l _=>firsts_length xs i l)
  simpa [sources,sourceSize,lives] using h

theorem repeats_length (xs : List Int) (i : Nat) : (repeats xs i).length=6*xs.length := by
  have h:=Weighted.flat_length xs (fun f=>[Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f]) 6 (by intro f hf; rfl)
  simpa [repeats,Nat.mul_comm] using h

theorem candle_length (xs : List Int) (i : Nat) : (candle xs i).length=candleSize xs.length := by
  simp only [candle,List.length_append,sources_length,repeats_length,List.length_cons,List.length_nil,candleSize]; omega

theorem sequence_length (n : Nat) (xs : List Int) (c : Component) :
    (sequence n xs c).length=totalSize n xs.length c := by
  have h:=Weighted.flat_length (List.range n) (candle xs) (candleSize xs.length) (fun i _=>candle_length xs i)
  simp only [sequence,List.length_append,h,List.length_range,List.length_map,lives,List.length_cons,totalSize]
  cases pad:mayPad c <;> simp [pad]

theorem flat_get_block {α β : Type} (xs : List α) (F : α→List β) (k : Nat)
    (sizes : ∀x∈xs,(F x).length=k) (i t : Nat) (hi : i<xs.length) (ht : t<k) :
    (xs.flatMap F)[i*k+t]?=(xs[i]?.bind (fun x=>(F x)[t]?)) := by
  induction xs generalizing i with
  | nil=>simp at hi
  | cons x xs ih=>
    have len:=sizes x List.mem_cons_self
    cases i with
    | zero=>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem?_cons_zero,Option.bind_some]
      exact List.getElem?_append_left (by omega)
    | succ i=>
      have bound : i<xs.length := by simp only [List.length_cons] at hi; omega
      simp only [List.flatMap_cons,Nat.add_mul,Nat.one_mul,List.getElem?_cons_succ]
      rw [List.getElem?_append_right (by omega),len]
      have eq : i*k+k+t-k=i*k+t := by omega
      rw [eq]
      exact ih (fun y hy=>sizes y (List.mem_cons_of_mem x hy)) i bound

end CandidateArena
end Ohlc
