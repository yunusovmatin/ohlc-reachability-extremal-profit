import NodePass.Keys
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Witness WitnessCertificate Efficient

theorem keys_work_charge {n : Nat} (w : Nat) (rs : Vector Nat n) (d : Nat) :
    (keysWork w rs d).bitOperations≤
      (500*(n+1)^2+(36*(n*n)+32*n+48)*d+12*d+200)*fee w := by
  let en := enumWork w n
  let stages := enumWork w d
  let sorted := Total.sortWork rs en.value
  let edges := gridWork w (fun i j => (⟨Sum.inl (edgeKey i j),8*fee w⟩ : BitWork (Ref n)))
  let paths := flatWork w (fun j => mapWork w (fun i =>
    (⟨Sum.inl (pathKey i j),8*fee w⟩ : BitWork (Ref n))) en.value) sorted.value
  let layers := flatWork w (fun s : Fin d =>
    gridWork w (fun (i j : Fin n) => (⟨Sum.inr (s.val,i,j),8*fee w⟩ : BitWork (Ref n)))) stages.value
  have enLen : en.value.length=n := by simp [en,enum_work_value]
  have dsLen : stages.value.length=d := by simp [stages,enum_work_value]
  have sortedLen : sorted.value.length=n := by simp [sorted,Total.sort_work_value,sort_length,enLen]
  have so := Total.sort_work_charge rs en.value
  rw [enLen] at so
  have edge : edges.bitOperations≤(28*(n*n)+32*n+16)*fee w :=
    grid_work_cost w _ 8 (by intro i j; exact Nat.le_refl _)
  have edgeLen : edges.value.length=n*n := by simp [edges,grid_work_value,grid_length]
  have row (j : Fin n) : (mapWork w (fun i =>
      (⟨Sum.inl (pathKey i j),8*fee w⟩ : BitWork (Ref n))) en.value).value.length=n := by
    simp [map_work_value,enLen]
  have pa := flat_work_cost w (fun j : Fin n => mapWork w (fun i =>
    (⟨Sum.inl (pathKey i j),8*fee w⟩ : BitWork (Ref n))) en.value) sorted.value
    (20*n+4) n (by
      intro j _
      have a := map_work_cost w (fun i =>
        (⟨Sum.inl (pathKey i j),8*fee w⟩ : BitWork (Ref n))) en.value 8 (fun _ _ => Nat.le_refl _)
      rwa [enLen] at a) (fun j _ => Nat.le_of_eq (row j))
  rw [sortedLen] at pa
  have pathLen : paths.value.length=n*n := by
    simp only [paths,flat_work_value]
    rw [Witness.flat_length _ _ n (fun j _ => row j),sortedLen]
  have layer := flat_work_cost w (fun s : Fin d =>
    gridWork w (fun (i j : Fin n) => (⟨Sum.inr (s.val,i,j),8*fee w⟩ : BitWork (Ref n)))) stages.value
    (28*(n*n)+32*n+16) (n*n)
    (fun s _ => grid_work_cost w _ 8 (by intro i j; exact Nat.le_refl _))
    (fun s _ => by simp [grid_work_value,grid_length])
  rw [dsLen] at layer
  have rawLen : (appendWork w edges.value paths.value).value.length=n*n+n*n := by
    simp only [append_work_value,List.length_append,edgeLen,pathLen]
  change en.bitOperations+stages.bitOperations+16*sorted.charge*fee w+
    edges.bitOperations+paths.bitOperations+layers.bitOperations+
    (appendWork w edges.value paths.value).bitOperations+
    (appendWork w (appendWork w edges.value paths.value).value layers.value).bitOperations+64*fee w≤_
  rw [append_work_cost,append_work_cost,edgeLen,rawLen]
  have so' := Nat.mul_le_mul_right (fee w) (Nat.mul_le_mul_left 16 so)
  change 16*sorted.charge*fee w≤16*(20*(n+1)^2)*fee w at so'
  change paths.bitOperations≤_ at pa
  change layers.bitOperations≤_ at layer
  change (12*n+4)*fee w+(12*d+4)*fee w+16*sorted.charge*fee w+
    edges.bitOperations+paths.bitOperations+layers.bitOperations+(8*(n*n)+4)*fee w+
    (8*(n*n+n*n)+4)*fee w+64*fee w≤_
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_one] at so' pa edge layer ⊢
  omega

end Ohlc.NodePass

