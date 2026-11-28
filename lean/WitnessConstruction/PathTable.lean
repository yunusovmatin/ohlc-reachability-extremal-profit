import WitnessConstruction.Predecessor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit MatrixStore

/-- An empty path uses n as its predecessor sentinel. An absent path has an
    infinity tag. A join's gain lives in the shared closure score matrix. -/
def pathOrdinal {n : Nat} : Option (Fin n) → Nat
  | none => n
  | some i => i.val

def pathWire {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (x : Option (Option (Fin n)×Int)) : Wire q :=
  match x with
  | none => infinityWire q
  | some (k,_) =>
    ProvenanceB.pointerWire large ⟨pathOrdinal k,by
      have bound : pathOrdinal k≤n := by cases k with
        | none => exact Nat.le_refl _
        | some f => exact Nat.le_of_lt f.isLt
      unfold Dimension at dim
      omega⟩

def pathIndexWeight {n : Nat} : Option (Option (Fin n)×Int) → Weight
  | none => .infinity
  | some (k,_) => .finite (Int.ofNat (pathOrdinal k))

theorem path_wire_value {q n : Nat} (large : 12<2^q) (dim : Dimension q n)
    (x : Option (Option (Fin n)×Int)) :
    decodeWire (pathWire large dim x)=pathIndexWeight x := by
  cases x with
  | none => exact decode_infinity q
  | some k => rcases k with ⟨p,w⟩; exact ProvenanceB.pointer_wire_value large _

def pathField {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (Wire q) :=
  let r := zeroPick H a z dim i j
  ⟨pathWire large dim r.value,r.bitOperations+8*fee q⟩

theorem path_field_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (i j : Fin n) : (pathField H large a z dim i j).bitOperations≤(30*n+22)*fee q := by
  have h := zero_pick_cost H large a z dim i j
  dsimp only [pathField]
  simp only [Nat.add_mul] at h ⊢
  omega

def storePaths {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) : Action q (Word q) :=
  materialise H large dim room (pathField H large a z dim)

theorem path_table_bound {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) :
    let out := storePaths H large a z dim room
    Extension H out.heap ∧ out.heap.next=H.next+2*n+1 ∧
    out.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 ∧
    out.bitOperations≤(60*n*n*n+60*n*n+46*n+22)*fee q := by
  have cost := materialise_cost H large dim room (pathField H large a z dim) ((30*n+22)*fee q)
    (path_field_cost H large a z dim)
  refine ⟨materialise_extension H large dim room _,materialise_next H large dim room _,
    materialise_words H large dim room _,?_⟩
  have eq : 2*n*n*((30*n+22)*fee q)+(16*n*n+46*n+22)*fee q=
    (60*n*n*n+60*n*n+46*n+22)*fee q := by
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_left_comm n 30 (n*fee q),
      Nat.mul_left_comm n 22 (fee q)]
    grind
  rw [eq] at cost
  exact cost

def readPath {q n : Nat} (H : Heap q) (p z : Word q) (dim : Dimension q n)
    (i j : Fin n) : BitWork (Option (Witness.Node n (ZeroKey n))) :=
  let index := readCell H p dim i j
  let gain := readCell H z dim i j
  let result :=
    match index.value,gain.value with
    | .finite (.ofNat k),.finite w =>
      if h : k<n then some ⟨i,j,0,w,.join (pathKey i ⟨k,h⟩) (edgeKey ⟨k,h⟩ j)⟩
      else if k=n then some ⟨i,j,0,w,.empty⟩ else none
    | _,_ => none
  ⟨result,index.bitOperations+gain.bitOperations+16*fee q⟩

theorem path_read_cost {q n : Nat} (H : Heap q) (p z : Word q) (dim : Dimension q n)
    (i j : Fin n) : (readPath H p z dim i j).bitOperations=26*fee q := by
  dsimp only [readPath]
  rw [read_cell_cost,read_cell_cost]
  omega

theorem path_table_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q)
    (A Z : Dense n) (ha : MatrixRep H a dim A) (hz : MatrixRep H z dim Z) :
    let out := storePaths H large a z dim room
    MatrixRep out.heap out.value dim (tabulate (fun i j => pathIndexWeight (zeroChoice A Z i j))) := by
  have value (i j : Fin n) : decodeWire (pathField H large a z dim i j).value=
      pathIndexWeight (zeroChoice A Z i j) := by
    dsimp only [pathField]
    rw [path_wire_value,zero_pick_value H a z dim A Z ha hz]
  have rep := materialise_rep H large dim room (pathField H large a z dim)
  simp only [value] at rep
  exact rep

theorem path_table_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q)
    (A : Dense n) (rank : Fin n → Nat) (ranked : Ranked (entries A) rank)
    (ha : MatrixRep H a dim A) (hz : MatrixRep H z dim (Efficient.closure A rank)) (i j : Fin n) :
    let out := storePaths H large a z dim room
    (readPath out.heap out.value z dim i j).value=pathData A (Efficient.closure A rank) i j := by
  let Z := Efficient.closure A rank
  let out := storePaths H large a z dim room
  have rep := path_table_rep H large a z dim room A Z ha hz
  have ext := (path_table_bound H large a z dim room).1
  have score := matrix_rep_extension ext z dim Z hz
  have choice := zero_choice_value A rank ranked i j
  change (readPath out.heap out.value z dim i j).value=pathData A Z i j
  dsimp only [readPath]
  rw [read_cell_value _ _ _ _ rep,entries_tabulate,read_cell_value _ _ _ _ score,←choice]
  cases h : zeroChoice A Z i j with
  | none => simp [pathIndexWeight,pickWeight,pathData,h]
  | some p =>
    rcases p with ⟨k,w⟩
    cases k with
    | none => simp [pathIndexWeight,pathOrdinal,pickWeight,pathData,h]
    | some k => simp [pathIndexWeight,pathOrdinal,pickWeight,pathData,h,k.isLt]

end Ohlc.WitnessConstruction

