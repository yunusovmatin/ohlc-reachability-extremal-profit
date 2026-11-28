import Ohlc.ArenaCodeLists

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

structure CodeStage {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code) where
  result : Action q (Word q)
  represented : CodesRep result.heap large result.value es
  next_eq : result.heap.next=H.next+es.length
  words_eq : result.heap.allocatedWords=H.allocatedWords+11*es.length
  extended : Extension H result.heap
  charge : result.bitOperations≤(108*es.length+4)*fee q

def codeStage {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) : CodeStage H large es :=
  let result:=storeCodes H large es fits room
  ⟨result.val,store_codes_rep H large es fits room,result.property,store_codes_words H large es fits room,
    store_codes_extension H large es fits room,store_codes_cost H large es fits room⟩

theorem code_stage_exact {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    (codeStage H large es fits room).result=(storeCodes H large es fits room).val := rfl

end Arena
end Ohlc
