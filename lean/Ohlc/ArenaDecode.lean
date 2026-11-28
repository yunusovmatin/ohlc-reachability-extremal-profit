import Ohlc.ArenaGeneratedCodes
import Ohlc.ArenaStoredStep

set_option autoImplicit false
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

/-- Proof/test decoder. It is not an uncharged active preparation stage. -/
def decodeCodes {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → List Code
  | 0,_ => []
  | n+1,p => let record:=readCodeNode H large p
            record.value.1::decodeCodes H large n record.value.2

theorem decode_codes_value {q : Nat} (H : Heap q) (large : 12<2^q) (p : Word q)
    (es : List Code) (rep : CodesRep H large p es) : decodeCodes H large es.length p=es := by
  induction rep with
  | nil => rfl
  | cons p tail packet e es node deq rest ih =>
    simp only [List.length_cons,decodeCodes,read_node_value H large p packet tail node,deq,ih]

end Arena
end Ohlc
