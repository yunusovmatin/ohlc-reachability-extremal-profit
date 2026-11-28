import RankedStore.InsertBranches

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena MatrixStore
attribute [local irreducible] putIndex readIndex rankLe insertBefore insertAfter insertEmpty

def insertCore {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (labels : Word q) (x : Fin n) :
    (m : Nat)→(H : Heap q)→(ptr : Word q)→Valid H large dim ptr m→
    H.next+m+1<2^q→IndexResult H large dim (m+1) (m+1) (64*(m+1))
  | 0,H,ptr,source,room=>insertEmpty H large dim x ptr source (by omega)
  | m+1,H,ptr,source,room=>
    let head:=readIndex H large dim ptr (valid_nonempty H large dim ptr source)
    let test:=rankLe H labels dim x head.value.1
    if test.value then
      insertBefore H large dim x ptr m source (by omega) head.bitOperations test.bitOperations
        (read_index_cost H large dim ptr _) (rank_le_cost H large labels dim x head.value.1)
    else
      let sub:=insertCore large dim labels x m H head.value.2 (valid_tail H large dim ptr source) (by omega)
      insertAfter H large dim head.value.1 m sub (by omega) head.bitOperations test.bitOperations
        (read_index_cost H large dim ptr _) (rank_le_cost H large labels dim x head.value.1)

end RankedStore
end Ohlc
