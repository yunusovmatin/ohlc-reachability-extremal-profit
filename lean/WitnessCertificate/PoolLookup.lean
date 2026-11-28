import WitnessCertificate.RootCheck
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Witness

theorem flat_get_fixed {α β : Type} (xs : List α) (f : α → List β) (m : Nat)
    (hm : ∀ a∈xs,(f a).length=m) (i : Nat) (hi : i<xs.length) (j : Nat) (hj : j<m) :
    (xs.flatMap f)[i*m+j]?=(f xs[i])[j]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have len := hm x (by simp)
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.zero_mul,Nat.zero_add,List.getElem_cons_zero]
      exact List.getElem?_append_left (by omega)
    | succ i =>
      have i' : i<xs.length := by simpa using hi
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul]
      rw [List.getElem?_append_right (by rw [len]; omega),len]
      have eq : i*m+m+j-m=i*m+j := by omega
      rw [eq]
      exact ih (fun a ha => hm a (by simp [ha])) i i'

theorem grid_get {α : Type} {n : Nat} (f : Fin n → Fin n → α) (i j : Fin n) :
    (grid f)[i.val*n+j.val]?=some (f i j) := by
  unfold grid
  rw [flat_get_fixed _ _ n (by simp) i.val (by simpa using i.isLt) j.val j.isLt]
  rw [List.getElem_finRange]
  simp

def cellIndex {n : Nat} (d : Nat) : Ref n → Nat
  | .inl k => (if k.isPath then n*n else 0)+k.start.val*n+k.finish.val
  | .inr (s,i,j) => (2+(d-1-s))*(n*n)+i.val*n+j.val

instance {n : Nat} (d : Nat) (k : Ref n) : Decidable (InStages d k) := by
  cases k <;> unfold InStages <;> infer_instance

/-- The double option distinguishes an out-of-range address from an
    allocated but absent node. -/
def decodedLookup {n : Nat} (d : Nat) (cells : List (Cell n)) (key : Ref n) : Option (Cell n) :=
  if InStages d key then cells[cellIndex d key]? else none

theorem decoded_pool_lookup {n : Nat} (p : Pool n) (key : Ref n)
    (valid : InStages p.layers.length key) :
    decodedLookup p.layers.length (poolImage p) key=some (p.lookup key) := by
  unfold decodedLookup
  rw [if_pos valid]
  cases key with
  | inl k =>
    rcases k with ⟨kind,i,j⟩
    have lt : i.val*n+j.val<n*n := by
      have b := Nat.mul_le_mul_right n (show i.val+1≤n by have h:=i.isLt; omega)
      rw [Nat.add_mul,Nat.one_mul] at b
      have h:=j.isLt
      omega
    cases kind with
    | false =>
      simp only [cellIndex,Bool.false_eq_true,if_false,Nat.zero_add,poolImage,List.append_assoc]
      rw [List.getElem?_append_left (by rw [grid_length]; exact lt)]
      exact grid_get _ _ _
    | true =>
      simp only [cellIndex,if_true,poolImage,List.append_assoc]
      rw [List.getElem?_append_right (by rw [grid_length]; omega),grid_length]
      have eq : n*n+i.val*n+j.val-n*n=i.val*n+j.val := by omega
      rw [eq,List.getElem?_append_left (by rw [grid_length]; exact lt)]
      exact grid_get _ _ _
  | inr k =>
    rcases k with ⟨s,i,j⟩
    let layerIndex := p.layers.length-1-s
    have sSmall : s<p.layers.length := valid
    have idxSmall : layerIndex<p.layers.reverse.length := by simp [layerIndex]; omega
    have cellSmall : i.val*n+j.val<n*n := by
      have b := Nat.mul_le_mul_right n (show i.val+1≤n by have h:=i.isLt; omega)
      rw [Nat.add_mul,Nat.one_mul] at b
      have h:=j.isLt
      omega
    rw [cellIndex,poolImage,List.append_assoc]
    change _[(2+layerIndex)*(n*n)+i.val*n+j.val]?=some (p.lookup (.inr (s,i,j)))
    rw [Nat.add_mul,Nat.two_mul,List.getElem?_append_right (by rw [grid_length]; omega),grid_length]
    rw [List.getElem?_append_right (by rw [grid_length]; omega),grid_length]
    have eq : n*n+n*n+layerIndex*(n*n)+i.val*n+j.val-n*n-n*n =
        layerIndex*(n*n)+(i.val*n+j.val) := by omega
    rw [eq,flat_get_fixed _ _ (n*n) (by intro _ _; rw [grid_length]) _ idxSmall _ cellSmall,grid_get]
    have flip : p.layers.reverse[layerIndex]=p.layers[s] := by
      rw [List.getElem_reverse]
      congr 1
      simp [layerIndex]
      omega
    simp [flip,Pool.lookup,List.getElem?_eq_getElem sSmall]

end Ohlc.WitnessCertificate

