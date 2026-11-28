import Ohlc.LoopPrefixInvariant

set_option autoImplicit false
namespace Ohlc
namespace Loop
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

structure InitialStage {q n : Nat} (H : Heap q) (dim : Dimension q n) where
  result : Action q (Matrices q)
  matrices : PairRep result.heap result.value dim (Scatter.empty n)
  extended : Extension H result.heap
  next_eq : result.heap.next=H.next+3
  words_eq : result.heap.allocatedWords=H.allocatedWords+4*n+6
  charge : result.bitOperations≤(20*n+30)*fee q

def initialStage {q n : Nat} (H : Heap q) (dim : Dimension q n) (room : H.next+3<2^q) : InitialStage H dim :=
  ⟨initialise H dim room,initialise_rep H dim room,initialise_extension H dim room,
    initialise_next H dim room,initialise_words H dim room,initialise_cost H dim room⟩

def countCodes (q : Nat) : List Code → BitWork Nat
  | [] => ⟨0,2*fee q⟩
  | _::es => let rest:=countCodes q es
             ⟨rest.value+1,rest.bitOperations+3*fee q⟩

theorem count_codes_value (q : Nat) (es : List Code) : (countCodes q es).value=es.length := by
  induction es with
  | nil => rfl
  | cons e es ih => dsimp only [countCodes]; rw [ih]; rfl

theorem count_codes_charge (q : Nat) (es : List Code) : (countCodes q es).bitOperations=(3*es.length+2)*fee q := by
  induction es with
  | nil => dsimp only [countCodes,List.length_nil]
  | cons e es ih =>
    dsimp only [countCodes]; rw [ih]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul]
    omega

end Loop
end Ohlc
