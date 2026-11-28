import NodePass
import RankedStore.Gate1
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier NodePass RankedStore Efficient

theorem block_index {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (sizes : ∀ x ∈ xs, (f x).length=m) (i j : Nat)
    (hi : i<xs.length) (hj : j<m) :
    (xs.flatMap f)[i*m+j]?=(f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx := sizes x List.mem_cons_self
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      have h : j<(f x).length := by omega
      simpa only [Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero] using
        (List.getElem?_append_left (l₂ := xs.flatMap f) h)
    | succ i =>
      have h : (f x).length ≤ (i+1)*m+j := by rw [hx,Nat.add_mul]; omega
      rw [List.getElem?_append_right h]
      have e : (i+1)*m+j-(f x).length=i*m+j := by rw [hx,Nat.add_mul]; omega
      rw [e]
      exact ih (fun y hy => sizes y (List.mem_cons_of_mem x hy)) i (by simpa using hi)

theorem grid_index {α : Type} {n : Nat} (f : Fin n → Fin n → α) (i j : Fin n) :
    ((List.finRange n).flatMap fun a => (List.finRange n).map (f a))[i.val*n+j.val]?=some (f i j) := by
  have hi : i.val<(List.finRange n).length := by simpa using i.isLt
  rw [block_index _ _ n (by simp) _ _ hi j.isLt]
  simp


theorem edge_index {n : Nat} (i j : Fin n) :
    ((edgeKeys n).map (Sum.inl : ZeroKey n → Ref n))[i.val*n+j.val]?=some (.inl (edgeKey i j)) := by
  rw [List.getElem?_map]
  rw [show (edgeKeys n)[i.val*n+j.val]?=some (edgeKey i j) from grid_index edgeKey i j]
  rfl

theorem path_index {n : Nat} (r : Fin n → Nat) (i : Fin n) (j : Nat)
    (hj : j<(sortRank r (List.finRange n)).length) :
    ((pathKeys r).map (Sum.inl : ZeroKey n → Ref n))[j*n+i.val]?=
      some (.inl (pathKey i (sortRank r (List.finRange n))[j])) := by
  rw [List.getElem?_map,pathKeys]
  rw [block_index _ _ n (by simp) j i.val hj i.isLt]
  simp

theorem row_bound {n : Nat} (i j : Fin n) : i.val*n+j.val<n*n := by
  have h := Nat.mul_le_mul_right n (show i.val+1≤n from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at h
  have h₂ := j.isLt
  omega

theorem layer_index {n d s : Nat} (hs : s<d) (i j : Fin n) :
    ((List.range d).flatMap (layerKeys n))[s*(n*n)+(i.val*n+j.val)]?=
      some (.inr (s,i,j)) := by
  have h : s<(List.range d).length := by simpa using hs
  rw [block_index _ _ (n*n) (fun _ _=>layer_keys_length _ _) _ _ h (row_bound i j)]
  simpa [layerKeys] using grid_index (fun a b : Fin n => (.inr (s,a,b) : Ref n)) i j

theorem edge_len (n : Nat) : (edgeKeys n).length=n*n := by
  unfold edgeKeys
  rw [Witness.flat_length _ _ n (by simp),List.length_finRange]

theorem path_len {n : Nat} (r : Fin n → Nat) : (pathKeys r).length=n*n := by
  unfold pathKeys
  rw [Witness.flat_length _ _ n (by simp),sort_length,List.length_finRange]

theorem chronology {n : Nat} (r : Fin n → Nat) (d : Nat) :
    keysFor r d=((edgeKeys n).map Sum.inl ++ (pathKeys r).map Sum.inl) ++
       (List.range d).flatMap (layerKeys n) := by
  simp only [keysFor,rawOrder,List.map_append]

theorem chrono_edge {n : Nat} (r : Fin n → Nat) (d : Nat) (i j : Fin n) :
    (keysFor r d)[i.val*n+j.val]?=some (.inl (edgeKey i j)) := by
  have h := row_bound i j
  rw [chronology,List.getElem?_append_left (by simpa [edge_len,path_len] using
    (Nat.lt_of_lt_of_le h (Nat.le_add_right (n*n) (n*n)))),
    List.getElem?_append_left (by simpa [edge_len] using h)]
  exact edge_index i j

theorem chrono_path {n : Nat} (r : Fin n → Nat) (d : Nat) (i j : Fin n) :
    (keysFor r d)[n*n+(j.val*n+i.val)]?=
      some (.inl (pathKey i ((sortRank r (List.finRange n)).get ⟨j.val,by simpa [sort_length] using j.isLt⟩))) := by
  have h := row_bound j i
  rw [chronology,List.getElem?_append_left (by simp [edge_len,path_len]; omega),
    List.getElem?_append_right (by simp [edge_len])]
  simpa [edge_len,sort_length] using path_index r i j.val (by simpa [sort_length] using j.isLt)

theorem chrono_layer {n d s : Nat} (r : Fin n → Nat) (hs : s<d) (i j : Fin n) :
    (keysFor r d)[(s+2)*(n*n)+(i.val*n+j.val)]?=some (.inr (s,i,j)) := by
  rw [chronology,List.getElem?_append_right (by simp [edge_len,path_len,Nat.add_mul,Nat.two_mul]; omega)]
  have e : (s+2)*(n*n)+(i.val*n+j.val)-
      ((edgeKeys n).map (Sum.inl : ZeroKey n → Ref n) ++ (pathKeys r).map Sum.inl).length=
      s*(n*n)+(i.val*n+j.val) := by simp [edge_len,path_len,Nat.add_mul,Nat.two_mul]; omega
  rw [e]
  exact layer_index hs i j

end Ohlc.StoredKeys

