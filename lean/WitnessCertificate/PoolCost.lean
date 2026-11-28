import WitnessCertificate.CollectCost
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Witness WitnessSchedule WitnessConstruction WitnessFinish MatrixStore

def packedRead {q n : Nat} (large : 12<2^q) (dim : Dimension q n) (v : BitWork (Cell n))
    (fit : ∀ x,v.value=some x → NodeFits (q+1) x) : BitWork (SlotPacket (q+1)) :=
  ⟨checkedPack large dim v.value fit,v.bitOperations+256*fee q⟩

def edgeWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (SlotPacket (q+1)) :=
  let r := readZeroEdge H large sp p dim i j
  packedRead large dim ⟨r.value.map (Witness.Node.mapRefs Sum.inl),r.bitOperations+8*fee q⟩
    (zero_edge_width H large sp p dim i j)

def pathWork {q n : Nat} (H : Heap q) (large : 12<2^q) (p z : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (SlotPacket (q+1)) :=
  let r := readPath H p z dim i j
  packedRead large dim ⟨r.value.map (Witness.Node.mapRefs Sum.inl),r.bitOperations+8*fee q⟩
    (zero_path_width H p z dim i j)

def layerWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (SlotPacket (q+1)) :=
  packedRead large dim (readLayer H large sp p dim i j) (layer_width H large sp p dim i j)

theorem edge_work_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (edgeWork H large sp p dim i j).bitOperations≤420*fee q := by
  have h := zero_read_cost H large sp p dim i j
  dsimp only [edgeWork,packedRead]
  omega

theorem path_work_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (p z : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (pathWork H large p z dim i j).bitOperations≤420*fee q := by
  dsimp only [pathWork,packedRead]
  rw [path_read_cost]
  omega

theorem layer_work_charge {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (layerWork H large sp p dim i j).bitOperations≤420*fee q := by
  have h := read_layer_cost H large sp p dim i j
  dsimp only [layerWork,packedRead]
  omega

theorem grid_bound {n : Nat} {α : Type} (q : Nat) (f : Fin n → Fin n → BitWork α)
    (h : ∀ i j,(f i j).bitOperations≤420*fee q) :
    (gridWork q f).bitOperations≤500*(n+1)^2*fee q := by
  have cost := grid_work_cost q f 420 h
  have ge : 440*(n*n)+32*n+16≤500*(n+1)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    omega
  exact Nat.le_trans cost (Nat.mul_le_mul_right _ ge)

def stagesWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) : Nat → Word q → BitWork (List (SlotPacket (q+1)))
  | 0,_ => ⟨[],4*fee q⟩
  | fuel+1,p =>
    let h := loadPrepared H p sp
    let l := gridWork q (layerWork H large sp p dim)
    let rest := stagesWork H large sp dim fuel h.value.vertices
    let out := appendWork q l.value rest.value
    ⟨out.value,h.bitOperations+l.bitOperations+rest.bitOperations+out.bitOperations+16*fee q⟩

theorem stages_work_value {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (fuel : Nat) (p : Word q) :
    (stagesWork H large sp dim fuel p).value=collectStages H large sp dim fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ k ih => simp only [stagesWork,append_work_value,grid_work_value,ih,collectStages]; rfl

theorem append_grid_bound {n q : Nat} {α : Type} (f : Fin n → Fin n → BitWork α) (tail : List α) :
    (appendWork q (gridWork q f).value tail).bitOperations≤12*(n+1)^2*fee q := by
  rw [append_work_cost,grid_work_value,grid_length]
  apply Nat.mul_le_mul_right
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  omega

theorem stages_work_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (fuel : Nat) (p : Word q) :
    (stagesWork H large sp dim fuel p).bitOperations≤(600*(n+1)^2*fuel+4)*fee q := by
  induction fuel generalizing p with
  | zero => simp [stagesWork]
  | succ k ih =>
    have h := ih (loadPrepared H p sp).value.vertices
    have g := grid_bound q (layerWork H large sp p dim) (layer_work_charge H large sp p dim)
    have a := append_grid_bound (q:=q) (layerWork H large sp p dim) (stagesWork H large sp dim k (loadPrepared H p sp).value.vertices).value
    dsimp only [stagesWork]
    rw [load_prepared_cost]
    have pos := Nat.one_le_pow 2 (n+1) (by omega)
    have v := Nat.mul_le_mul_right (fee q) pos
    have eq : 600*(n+1)^2*(k+1)=600*(n+1)^2*k+600*(n+1)^2 := by rw [Nat.mul_add,Nat.mul_one]
    rw [eq]
    simp only [Nat.add_mul,Nat.mul_assoc] at h g a v ⊢
    omega

def poolWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) : BitWork (List (SlotPacket (q+1))) :=
  let e := gridWork q (edgeWork H large sp x.zero.boundary dim)
  let z := gridWork q (pathWork H large x.zero.paths x.zero.closure dim)
  let s := stagesWork H large sp dim x.current.dir.length.val x.current.dir.head
  let t := appendWork q z.value s.value
  let u := appendWork q e.value t.value
  ⟨u.value,e.bitOperations+z.bitOperations+s.bitOperations+t.bitOperations+u.bitOperations+16*fee q⟩

theorem pool_work_value {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) :
    (poolWork H large sp dim x).value=collectPool H large sp dim x := by
  simp only [poolWork,append_work_value,grid_work_value,stages_work_value,collectPool,List.append_assoc]
  rfl

theorem pool_work_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) :
    (poolWork H large sp dim x).bitOperations≤(600*(n+1)^2*(x.current.dir.length.val+2)+20)*fee q := by
  let e := gridWork q (edgeWork H large sp x.zero.boundary dim)
  let z := gridWork q (pathWork H large x.zero.paths x.zero.closure dim)
  let s := stagesWork H large sp dim x.current.dir.length.val x.current.dir.head
  let t := appendWork q z.value s.value
  let u := appendWork q e.value t.value
  have ec : e.bitOperations≤500*(n+1)^2*fee q := grid_bound _ _ (edge_work_charge H large sp x.zero.boundary dim)
  have zc : z.bitOperations≤500*(n+1)^2*fee q := grid_bound _ _ (path_work_charge H large x.zero.paths x.zero.closure dim)
  have sc : s.bitOperations≤(600*(n+1)^2*x.current.dir.length.val+4)*fee q := stages_work_cost _ _ _ _ _ _
  have tc : t.bitOperations≤12*(n+1)^2*fee q := append_grid_bound _ _
  have uc : u.bitOperations≤12*(n+1)^2*fee q := append_grid_bound _ _
  change e.bitOperations+z.bitOperations+s.bitOperations+t.bitOperations+u.bitOperations+16*fee q≤_
  have eq : 600*(n+1)^2*(x.current.dir.length.val+2)=600*(n+1)^2*x.current.dir.length.val+1200*(n+1)^2 := by
    have m : 600*(n+1)^2*2=1200*(n+1)^2 := by
      rw [←show (600*2:Nat)=1200 by decide]
      ac_rfl
    rw [Nat.mul_add,m]
  rw [eq]
  simp only [Nat.add_mul,Nat.mul_assoc] at ec zc sc tc uc ⊢
  omega

end Ohlc.WitnessCertificate
