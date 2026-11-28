import StoredKeys.Positions
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore

/-- Follow the represented pointer chain with a constant live register set.
    The accumulated charge and the list witness are cost/proof data. -/
def columnScan {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n) :
    (i m : Nat) → (ptr : Word q) → Valid H large dim ptr m → i<m → Nat → BitWork (Fin n)
  | _,0,_,_,h,_ => False.elim (Nat.not_lt_zero _ h)
  | 0,_+1,ptr,valid,_,cost =>
    let head := readIndex H large dim ptr (valid_nonempty H large dim ptr valid)
    ⟨head.value.1,cost+head.bitOperations+4*fee q⟩
  | i+1,m+1,ptr,valid,h,cost =>
    let head := readIndex H large dim ptr (valid_nonempty H large dim ptr valid)
    columnScan H large dim i m head.value.2 (valid_tail H large dim ptr valid) (Nat.lt_of_succ_lt_succ h)
      (cost+head.bitOperations+4*fee q)

def columnAt {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i m : Nat) (ptr : Word q) (valid : Valid H large dim ptr m) (h : i<m) : BitWork (Fin n) :=
  columnScan H large dim i m ptr valid h 0

theorem column_scan_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i m : Nat) (ptr : Word q) (valid : Valid H large dim ptr m) (h : i<m) (cost : Nat) :
    (columnScan H large dim i m ptr valid h cost).bitOperations=cost+14*(i+1)*fee q := by
  induction m generalizing i ptr cost with
  | zero => omega
  | succ m ih =>
    cases i <;> simp only [columnScan,read_index_cost,ih,Nat.mul_add,Nat.mul_one,Nat.add_mul] <;> omega

theorem column_at_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (i m : Nat) (ptr : Word q) (valid : Valid H large dim ptr m) (h : i<m) :
    (columnAt H large dim i m ptr valid h).bitOperations=14*(i+1)*fee q := by
  simpa only [columnAt,Nat.zero_add] using column_scan_charge H large dim i m ptr valid h 0

theorem column_scan_value {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (xs : List (Fin n)) (ptr : Word q) (rep : IndexRep H large dim ptr xs)
    (i : Nat) (h : i<xs.length) (cost : Nat) :
    (columnScan H large dim i xs.length ptr ⟨xs,rfl,rep⟩ h cost).value=xs[i] := by
  induction rep generalizing i cost with
  | nil => simp at h
  | cons ptr tail x xs node rest ih =>
    have read := read_index_exact H large dim ptr tail x xs
      (show NonemptyIndex H large dim ptr from ⟨x,xs,.cons ptr tail x xs node rest⟩) node
    cases i with
    | zero =>
      simpa only [List.length_cons,columnScan,List.getElem_cons_zero] using congrArg Prod.fst read
    | succ i =>
      have hi : i<xs.length := by simp only [List.length_cons] at h; omega
      simp only [List.length_cons,columnScan,List.getElem_cons_succ]
      have step (p : Word q) (valid : Valid H large dim p xs.length) (e : p=tail) (ac : Nat) :
          (columnScan H large dim i xs.length p valid hi ac).value=xs[i] := by
        subst p
        exact ih i hi ac
      exact step _ _ (congrArg Prod.snd read) _

theorem column_at_value {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (xs : List (Fin n)) (ptr : Word q) (rep : IndexRep H large dim ptr xs)
    (i : Nat) (h : i<xs.length) :
    (columnAt H large dim i xs.length ptr ⟨xs,rfl,rep⟩ h).value=xs[i] :=
  column_scan_value H large dim xs ptr rep i h 0

theorem column_at_value_count {q n m : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (xs : List (Fin n)) (ptr : Word q) (rep : IndexRep H large dim ptr xs)
    (len : xs.length=m) (i : Nat) (h : i<m) :
    (columnAt H large dim i m ptr ⟨xs,len,rep⟩ h).value=xs.get ⟨i,by omega⟩ := by
  subst m
  exact column_at_value H large dim xs ptr rep i h

end Ohlc.StoredKeys

