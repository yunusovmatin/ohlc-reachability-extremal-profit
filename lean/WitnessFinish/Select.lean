import WitnessFinish.Locate
set_option autoImplicit false
namespace Ohlc.WitnessFinish
open Storage Bit Tropical Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration

/-- A bounded-width reference to a cell in an actual stored witness table. -/
structure Hit (q : Nat) where
  address : Word q
  stage : Option (Word q)
  start : Word q
  finish : Word q
  score : Wire q
  count : Word q
  deriving DecidableEq

def Hit.root {q : Nat} (n : Nat) (h : Hit q) : Option (Root n) := do
  let i ← checkedIndex n h.start.val
  let j ← checkedIndex n h.finish.val
  rootView (h.stage.map Fin.val) i j (decodeWire h.score)

def cellWord {q n : Nat} (dim : Dimension q n) (i : Fin n) : Word q :=
  ⟨i.val,by have hi := i.isLt; unfold Dimension at dim; omega⟩

def selectCell {q n : Nat} (H : Heap q) (space : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (i j : Fin n) : BitWork (Option (Hit q)) :=
  let r := x.current.root
  let wire := readEncoded H r.score dim i j
  if wire.value.tag.val=0 then ⟨none,wire.bitOperations+8*fee q⟩ else
    let whereAt : BitWork (Option (Word q)) :=
      match r.stage with
      | none => ⟨some x.zero.paths,0⟩
      | some key => locate H space key x.current.dir.length.val x.current.dir.head
    ⟨whereAt.value.map (fun p => ⟨p,r.stage,cellWord dim i,cellWord dim j,wire.value,r.count⟩),
      wire.bitOperations+whereAt.bitOperations+24*fee q⟩

def selectTerminal {q n : Nat} (H : Heap q) (space : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) : BitWork (Option (Hit q)) :=
  let endpoints := readEndpoints H x.zero.boundary space dim
  let hit := match endpoints.value with
    | (some i,some j) => selectCell H space dim x i j
    | _ => ⟨none,0⟩
  ⟨hit.value,endpoints.bitOperations+hit.bitOperations+8*fee q⟩

theorem select_cell_cost {q n : Nat} (H : Heap q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (i j : Fin n) :
    (selectCell H sp dim x i j).bitOperations≤(56*x.current.dir.length.val+34)*fee q := by
  dsimp only [selectCell]
  rw [read_encoded_cost]
  split
  · dsimp only
    rw [Nat.add_mul]
    omega
  · cases stage : x.current.root.stage with
    | none => dsimp only; rw [Nat.add_mul]; omega
    | some k =>
      have h := locate_cost H sp k x.current.dir.length.val x.current.dir.head
      dsimp only
      rw [Nat.add_mul] at h ⊢
      omega

theorem select_terminal_cost {q n : Nat} (H : Heap q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) :
    (selectTerminal H sp dim x).bitOperations≤(56*x.current.dir.length.val+98)*fee q := by
  dsimp only [selectTerminal]
  rw [endpoint_read_cost]
  rcases eq : (readEndpoints H x.zero.boundary sp dim).value with ⟨a,b⟩
  cases a <;> cases b
  all_goals dsimp only
  all_goals rw [Nat.add_mul]
  any_goals omega
  rename_i i j
  have h := select_cell_cost H sp dim x i j
  rw [Nat.add_mul] at h
  omega

def CellsValid {n : Nat} (s : Witness.State n) : Prop :=
  ∀ i j (r : Root n), s.roots.cells[i][j]=some r → ∃ node, s.pool.lookup r.reference=some node ∧
    node.start=i ∧ node.finish=j ∧ node.count=s.roots.count ∧ node.gain=r.gain

/-- The actual selected address resolves to the exact node, including its
    instruction and child references. The zero-table branch uses its path table. -/
def AtNode {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (h : Hit q) (node : Witness.Node n (Ref n)) : Prop :=
  ∃ i j : Fin n, h.start.val=i.val ∧ h.finish.val=j.val ∧
    match h.stage with
    | none => h.address=x.zero.paths ∧
      ((readPath H h.address x.zero.closure dim i j).value.map (Witness.Node.mapRefs Sum.inl))=some node
    | some k => ∃ f, StoredPreparation.Node H h.address sp f ∧ f.labels=k ∧
      (readLayer H large sp h.address dim i j).value=some node

theorem hit_view {q n : Nat} (dim : Dimension q n) (i j : Fin n) (p : Word q)
    (stage : Option (Word q)) (w : Wire q) (c : Word q) :
    (Hit.mk p stage (cellWord dim i) (cellWord dim j) w c).root n=
      rootView (stage.map Fin.val) i j (decodeWire w) := by
  unfold Hit.root
  rw [checked_index_value (cellWord dim i).val i rfl]
  change (some i).bind _=_
  dsimp only [Option.bind]
  rw [checked_index_value (cellWord dim j).val j rfl]
  rfl

theorem finite_tag {q : Nat} (w : Wire q) (s : Int) (h : decodeWire w=.finite s) :
    w.tag.val≠0 := by
  intro z
  simp [decodeWire,z] at h

theorem infinite_tag {q : Nat} (w : Wire q) (h : decodeWire w=.infinity) : w.tag.val=0 := by
  by_cases z : w.tag.val=0
  · exact z
  · unfold decodeWire at h
    rw [if_neg z] at h
    split at h <;> contradiction

end Ohlc.WitnessFinish
