import ParserRepair.FixedStore
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical

/-- Fixed-record loads from the original allocation. The executable index is
    the absolute array offset. The list has at most 22 words at every call site. -/
def directBlock {w : Nat} (a : Array (Word w)) :
    (k base : Nat) → base+k≤a.size → BitWork (List (Word w))
  | 0,_,_ => ⟨[],8*fee (parserWidth w)⟩
  | k+1,base,backed =>
    let head := arrayWord a ⟨base,by omega⟩
    let tail := directBlock a k (base+1) (by omega)
    ⟨head.value::tail.value,head.bitOperations+tail.bitOperations+16*fee (parserWidth w)⟩

theorem direct_block_value {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    (directBlock a k base backed).value=(a.toList.drop base).take k := by
  induction k generalizing base with
  | zero => rfl
  | succ k ih =>
    have bound : base<a.toList.length := by rw [Array.length_toList]; omega
    simp only [directBlock,ih,List.drop_eq_getElem_cons bound,List.take_succ_cons,arrayWord,Array.getElem_toList]

theorem direct_block_cost {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    (directBlock a k base backed).bitOperations≤(17*k+8)*fee (parserWidth w) := by
  induction k generalizing base with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have tail := ih (base+1) (by omega)
    have h := parser_fee_mono w
    simp only [directBlock,arrayWord,Nat.mul_add,Nat.add_mul,Nat.mul_one] at tail ⊢
    omega

attribute [local irreducible] fixedRead directBlock

/-- Fixed protocol records use the verified allocation, readout and
    scoped release in the scratch store. The general reader is retained
    for the all-length comparison lemma. -/
def readBlock {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    BitWork (List (Word w)) :=
  if small : k≤22 then
    let record := fixedRead a k base backed small
    ⟨record.value,record.bitOperations+4*fee (parserWidth w)⟩
  else
    let out := directBlock a k base backed
    ⟨out.value,out.bitOperations+4*fee (parserWidth w)⟩

theorem read_block_value {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    (readBlock a k base backed).value=(a.toList.drop base).take k := by
  unfold readBlock
  split
  · exact fixed_read_value _ _ _ _ _
  · exact direct_block_value _ _ _ _

theorem read_block_cost {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    (readBlock a k base backed).bitOperations≤(17*k+12)*fee (parserWidth w) := by
  unfold readBlock
  split
  · rename_i small
    have b := fixed_read_cost a k base backed small
    simp only [Nat.add_mul] at b ⊢
    omega
  · have b := direct_block_cost a k base backed
    simp only [Nat.add_mul] at b ⊢
    omega

theorem take_block_formula {w : Nat} (k : Nat) (xs : List (Word w)) :
    (takeBlock k xs).value=if k≤xs.length then some (xs.take k,xs.drop k) else none := by
  induction k generalizing xs with
  | zero => simp [takeBlock]
  | succ k ih =>
    cases xs with
    | nil => simp [takeBlock]
    | cons a as =>
      simp only [takeBlock,ih,List.length_cons,List.take_succ_cons,List.drop_succ_cons,Nat.add_le_add_iff_right]
      split <;> rfl

theorem read_block_at {w : Nat} (a : Array (Word w)) (k base : Nat) (backed : base+k≤a.size) :
    (takeBlock k (a.toList.drop base)).value=
      some ((readBlock a k base backed).value,a.toList.drop (base+k)) := by
  rw [take_block_formula,if_pos (by rw [List.length_drop,Array.length_toList]; omega),
    read_block_value,List.drop_drop]

theorem read_block_absent {w : Nat} (a : Array (Word w)) (k base : Nat) (pos : 0<k)
    (short : ¬base+k≤a.size) : (takeBlock k (a.toList.drop base)).value=none := by
  rw [take_block_formula,if_neg (by rw [List.length_drop,Array.length_toList]; omega)]

theorem block_address {w : Nat} (x : External w) (ok : BoundaryOK x)
    (k base : Nat) (h : base+k≤x.words.size) (j : Fin k) :
    base+j.val<x.words.size ∧ base+j.val<2^w := by
  have size := ok.2.2
  rw [ok.2.1] at size
  have jlt := j.isLt
  omega

end Ohlc.ParserRepair



