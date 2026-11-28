import StoredKeys.RankInput
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore StoredPreparation

/-- The header fields supply the numerical dimension and stage count at runtime.
    Equality to the prepared dimension is erased. -/
def headerStep {q w n : Nat} (H : Heap q) (large : 12<2^q)
    (dim : Dimension q n) (ptr : Word q) (valid : Valid H large dim ptr n) (pos : 0<n)
    (count d : Word w) (eq : count.val=n) (wire : 12<2^w)
    (space : extent n d.val<2^parserWidth w) :
    Cursor w → BitWork (Option (RefPacket w × Cursor w)) :=
  nextKey H large (n:=count.val) (eq.symm ▸ dim) ptr
    (by revert valid; cases eq; exact id) (eq.symm ▸ pos) d count.isLt wire
    (by rw [eq]; exact space)

theorem header_step_exact {q w n : Nat} (H : Heap q) (large : 12<2^q)
    (dim : Dimension q n) (ptr : Word q) (valid : Valid H large dim ptr n) (pos : 0<n)
    (count d : Word w) (eq : count.val=n) (wire : 12<2^w)
    (space : extent n d.val<2^parserWidth w) :
    headerStep H large dim ptr valid pos count d eq wire space=
    nextKey H large dim ptr valid pos d (eq ▸ count.isLt) wire space := by
  subst n
  rfl

end Ohlc.StoredKeys

