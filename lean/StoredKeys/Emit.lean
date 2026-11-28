import StoredKeys.Columns
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient

def extent (n d : Nat) : Nat := (d+2)*(n*n)

theorem position_split (n k : Nat) :
    k=(k/n/n)*(n*n)+((k/n%n)*n+k%n) := by
  calc
    k=(k/n)*n+k%n := (Nat.div_add_mod k n).symm.trans (by rw [Nat.mul_comm])
    _=((k/n/n)*n+k/n%n)*n+k%n := by
      apply congrArg (fun x : Nat => x*n+k%n)
      simpa only [Nat.mul_comm n (k/n/n)] using (Nat.div_add_mod (k/n) n).symm
    _=_ := by simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

theorem block_lt {n d k : Nat} (small : k<extent n d) :
    k/n/n<d+2 := by
  by_cases h : k/n/n<d+2
  · exact h
  · have bad : d+2≤k/n/n := by omega
    have h := Nat.mul_le_mul_right (n*n) bad
    have eq := position_split n k
    unfold extent at small
    omega

def keyAt {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : Valid H large dim ptr n) (pos : 0<n)
    (d k : Nat) (_small : k<extent n d) (width : Nat) : BitWork (Ref n) :=
  let block := k/n/n
  let row : Fin n := ⟨k/n%n,Nat.mod_lt _ pos⟩
  let col : Fin n := ⟨k%n,Nat.mod_lt _ pos⟩
  if block=0 then ⟨.inl (edgeKey row col),32*fee width⟩
  else if block=1 then
    let j := columnAt H large dim row.val n ptr valid row.isLt
    ⟨.inl (pathKey col j.value),j.bitOperations+32*fee width⟩
  else ⟨.inr (block-2,row,col),32*fee width⟩

theorem key_at_stage {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : Valid H large dim ptr n) (pos : 0<n)
    (d k : Nat) (small : k<extent n d) (width : Nat) :
    InStages d (keyAt H large dim ptr valid pos d k small width).value := by
  unfold keyAt
  dsimp only
  split
  · trivial
  · rename_i edge
    split
    · trivial
    · rename_i path
      have h := block_lt small
      change k/n/n-2<d
      generalize eq : k/n/n=u at edge path h ⊢
      omega

theorem key_at_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (valid : Valid H large dim ptr n) (pos : 0<n)
    (d k : Nat) (small : k<extent n d) (width : Nat) :
    (keyAt H large dim ptr valid pos d k small width).bitOperations≤
      14*n*fee q+32*fee width := by
  unfold keyAt
  dsimp only
  split
  · simp
  · split
    · simp only [column_at_charge]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
        (show k/n%n+1≤n from Nat.mod_lt _ pos))) _
    · simp

theorem key_at_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (r : Fin n → Nat)
    (rep : IndexRep H large dim ptr (sortRank r (List.finRange n))) (pos : 0<n)
    (d k : Nat) (small : k<extent n d) (width : Nat) :
    (keysFor r d)[k]?=some
      (keyAt H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos d k small width).value := by
  let row : Fin n := ⟨k/n%n,Nat.mod_lt _ pos⟩
  let col : Fin n := ⟨k%n,Nat.mod_lt _ pos⟩
  have loc : k=(k/n/n)*(n*n)+(row.val*n+col.val) := position_split n k
  by_cases edge : k/n/n=0
  · have atEdge : k=row.val*n+col.val := by rw [edge,Nat.zero_mul,Nat.zero_add] at loc; exact loc
    simp only [keyAt,if_pos edge]
    conv => lhs; rw [atEdge]
    exact chrono_edge r d row col
  by_cases path : k/n/n=1
  · have atPath : k=n*n+(row.val*n+col.val) := by rw [path,Nat.one_mul] at loc; exact loc
    simp only [keyAt,if_neg edge,if_pos path]
    rw [column_at_value_count H large dim _ ptr rep (by simp [sort_length])]
    conv => lhs; rw [atPath]
    exact chrono_path r d col row
  have h := block_lt small
  have two : 2≤k/n/n := by
    generalize t : k/n/n=u at edge path ⊢
    omega
  have eq : k/n/n-2+2=k/n/n := Nat.sub_add_cancel two
  have within : k/n/n-2<d := by omega
  simp only [keyAt,if_neg edge,if_neg path]
  conv => lhs; rw [loc,←eq]
  exact chrono_layer r within row col

end Ohlc.StoredKeys

