import WitnessCertificate.ReadBounds
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessConstruction WitnessFinish MatrixStore

abbrev Cell (n : Nat) := Option (Witness.Node n (Ref n))

def grid {n : Nat} {α : Type} (f : Fin n → Fin n → α) : List α :=
  (List.finRange n).flatMap fun i => (List.finRange n).map (f i)

def checkedPack {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (v : Cell n) (fit : ∀ x,v=some x → NodeFits (q+1) x) : SlotPacket (q+1) :=
  match v with
  | none => blankSlot _
  | some x => encodeNode (widened_large large) (dimension_wide dim) x (fit x rfl)

theorem checked_pack_exact {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (v : Cell n) (fit : ∀ x,v=some x → NodeFits (q+1) x) (d : Nat)
    (refs : ∀ x,v=some x → InstructionStages d x.instruction) :
    decodeSlot (widened_large large) n d (checkedPack large dim v fit)=some v := by
  cases v with
  | none => exact decode_blank _ _ _
  | some x => exact decode_encode_node _ _ x (fit x rfl) d (refs x rfl)

def edgeSlot {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : SlotPacket (q+1) :=
  checkedPack large dim ((readZeroEdge H large sp p dim i j).value.map (Witness.Node.mapRefs Sum.inl))
    (zero_edge_width H large sp p dim i j)

def pathSlot {q n : Nat} (H : Heap q) (large : 12<2^q) (p z : Word q)
    (dim : Dimension q n) (i j : Fin n) : SlotPacket (q+1) :=
  checkedPack large dim ((readPath H p z dim i j).value.map (Witness.Node.mapRefs Sum.inl))
    (zero_path_width H p z dim i j)

def layerSlot {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (p : Word q)
    (dim : Dimension q n) (i j : Fin n) : SlotPacket (q+1) :=
  checkedPack large dim (readLayer H large sp p dim i j).value (layer_width H large sp p dim i j)

/-- One traversal of the existing backwards links. Serialize each stage in
    descending ordinal order. The logical keys retain their original ordinals. -/
def collectStages {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) : Nat → Word q → List (SlotPacket (q+1))
  | 0,_ => []
  | fuel+1,p =>
    let hdr := loadPrepared H p sp
    grid (layerSlot H large sp p dim) ++ collectStages H large sp dim fuel hdr.value.vertices

def collectPool {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) : List (SlotPacket (q+1)) :=
  grid (edgeSlot H large sp x.zero.boundary dim) ++
  grid (pathSlot H large x.zero.paths x.zero.closure dim) ++
  collectStages H large sp dim x.current.dir.length.val x.current.dir.head

def decodeCells {w : Nat} (large : 12<2^w) (n d : Nat) :
    List (SlotPacket w) → Option (List (Cell n))
  | [] => some []
  | p::ps => match decodeSlot large n d p with
    | none => none
    | some v => (decodeCells large n d ps).map (List.cons v)

theorem decode_cells_append {w : Nat} (large : 12<2^w) (n d : Nat)
    (a b : List (SlotPacket w)) (u v : List (Cell n))
    (x : decodeCells large n d a=some u) (y : decodeCells large n d b=some v) :
    decodeCells large n d (a++b)=some (u++v) := by
  induction a generalizing u with
  | nil => cases x; exact y
  | cons p ps ih =>
    cases h : decodeSlot large n d p with
    | none => simp [decodeCells,h] at x
    | some node =>
      cases hh : decodeCells large n d ps with
      | none => simp [decodeCells,h,hh] at x
      | some tail =>
        simp only [decodeCells,h,hh,Option.map_some,Option.some.injEq] at x
        subst u
        have z := ih tail hh
        simp only [List.cons_append,decodeCells,h,z,Option.map_some]

theorem decode_cells_map {w n α : Nat} (large : 12<2^w) (d : Nat)
    (ps : List (Fin α)) (f : Fin α → SlotPacket w) (g : Fin α → Cell n)
    (h : ∀ i ∈ ps, decodeSlot large n d (f i)=some (g i)) :
    decodeCells large n d (ps.map f)=some (ps.map g) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons,decodeCells,h p (by simp),ih (fun i hi => h i (by simp [hi])),Option.map_some]

theorem decode_grid {w n : Nat} (large : 12<2^w) (d : Nat)
    (f : Fin n → Fin n → SlotPacket w) (g : Fin n → Fin n → Cell n)
    (h : ∀ i j,decodeSlot large n d (f i j)=some (g i j)) :
    decodeCells large n d (grid f)=some (grid g) := by
  unfold grid
  suffices each : ∀ rows : List (Fin n),
      decodeCells large n d (rows.flatMap (fun i => (List.finRange n).map (f i)))=
        some (rows.flatMap (fun i => (List.finRange n).map (g i))) by exact each _
  intro rows
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    apply decode_cells_append _ _ _ _ _ _ _ _ ih
    exact decode_cells_map _ _ _ _ _ (fun j _ => h i j)

theorem grid_length {n : Nat} {α : Type} (f : Fin n → Fin n → α) : (grid f).length=n*n := by
  unfold grid
  rw [List.length_flatMap]
  simp only [List.length_map,List.length_finRange]
  rw [Witness.sum_constant _ _ n (by intros; rfl),List.length_finRange]

theorem collect_stages_length {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (d : Nat) (p : Word q) :
    (collectStages H large sp dim d p).length=d*(n*n) := by
  induction d generalizing p with
  | zero => simp [collectStages]
  | succ d ih =>
    simp only [collectStages,List.length_append,grid_length,ih,Nat.succ_mul,Nat.add_comm]

theorem collect_pool_length {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) :
    (collectPool H large sp dim x).length=(x.current.dir.length.val+2)*(n*n) := by
  rw [collectPool,List.length_append,List.length_append,grid_length,grid_length,collect_stages_length,Nat.add_mul]
  simp only [Nat.two_mul]
  omega

end Ohlc.WitnessCertificate
