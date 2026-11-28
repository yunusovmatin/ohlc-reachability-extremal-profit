import GuardedVerifier
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.NodePass
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Efficient Tropical

def labels {n : Nat} (r : Fin n → Nat) : Vector Nat n := Vector.ofFn r

def keysFor {n : Nat} (r : Fin n → Nat) (d : Nat) : List (Ref n) :=
  (rawOrder r).map Sum.inl ++ (List.range d).flatMap (layerKeys n)

def keysWork {n : Nat} (w : Nat) (rs : Vector Nat n) (d : Nat) : BitWork (List (Ref n)) :=
  let en := enumWork w n
  let stages := enumWork w d
  let sorted := Total.sortWork rs en.value
  let edges := gridWork w (fun i j => ⟨Sum.inl (edgeKey i j),8*fee w⟩)
  let paths := flatWork w (fun j => mapWork w (fun i => ⟨Sum.inl (pathKey i j),8*fee w⟩) en.value) sorted.value
  let layers := flatWork w (fun s : Fin d =>
    gridWork w (fun (i j : Fin n) => ⟨Sum.inr (s.val,i,j),8*fee w⟩)) stages.value
  let raw := appendWork w edges.value paths.value
  let all := appendWork w raw.value layers.value
  ⟨all.value,en.bitOperations+stages.bitOperations+16*sorted.charge*fee w+
    edges.bitOperations+paths.bitOperations+layers.bitOperations+raw.bitOperations+all.bitOperations+64*fee w⟩

theorem fin_values_range (d : Nat) : (List.finRange d).map Fin.val=List.range d := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    simp

theorem keys_work_value {n : Nat} (w : Nat) (rs : Vector Nat n) (d : Nat) :
    (keysWork w rs d).value=keysFor (fun i => rs[i]) d := by
  simp only [keysWork,append_work_value,grid_work_value,flat_work_value,map_work_value,enum_work_value,
    Total.sort_work_value,keysFor,rawOrder,edgeKeys,pathKeys,layerKeys,grid,List.map_append,List.map_flatMap,List.map_map]
  have layers : (List.finRange d).flatMap (fun (s : Fin d) =>
      (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => (Sum.inr (s.val,i,j) : Ref n)))) =
      (List.range d).flatMap (fun s => (List.finRange n).flatMap
        (fun i => (List.finRange n).map (fun j => (Sum.inr (s,i,j) : Ref n)))) := by
    conv => rhs; rw [←fin_values_range d,List.flatMap_map]
  rw [layers]
  rfl

theorem layer_keys_length (n d : Nat) : (layerKeys n d).length=n*n := by
  unfold layerKeys
  rw [Witness.flat_length _ _ n (by simp),List.length_finRange]

theorem keys_for_length {n : Nat} (r : Fin n → Nat) (d : Nat) :
    (keysFor r d).length=(d+2)*(n*n) := by
  unfold keysFor
  rw [List.length_append,List.length_map,raw_order_length,
    Witness.flat_length _ _ (n*n) (fun i _ => layer_keys_length n i),List.length_range]
  rw [Nat.mul_assoc, Nat.add_mul, Nat.add_comm]

theorem shaped_stages_bound (I : Instance) {d m : Nat}
    (shape : m=(d+2)*((Bridge.vertices I).length*(Bridge.vertices I).length)) :
    d+2≤m ∧ (Bridge.vertices I).length≤m := by
  let n := (Bridge.vertices I).length
  have nz : 1≤n := by have h := (Bridge.sourceIndex I).isLt; dsimp only [n]; omega
  have nSq : n≤n*n := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left n nz
  have dSq : d+2≤(d+2)*(n*n) := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (d+2) (show 1≤n*n by omega)
  have aSq : n*n≤(d+2)*(n*n) := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right (n*n) (show 1≤d+2 by omega)
  exact ⟨shape ▸ dSq,shape ▸ Nat.le_trans nSq aSq⟩

theorem generated_key_stage {n : Nat} (r : Fin n → Nat) (d : Nat) (key : Ref n)
    (mem : key∈keysFor r d) : InStages d key := by
  rw [keysFor,List.mem_append] at mem
  rcases mem with z | stage
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp z
    trivial
  · obtain ⟨s,hs,rest⟩ := List.mem_flatMap.mp stage
    obtain ⟨i,_,rest⟩ := List.mem_flatMap.mp rest
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp rest
    exact List.mem_range.mp hs

theorem keys_match (I : Instance) (d : Nat) :
    keysFor (zeroRank I) d=decodedKeys I d := rfl

end Ohlc.NodePass

