import WitnessConstruction.Predecessor
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Ohlc.WitnessConstruction
open Tropical Efficient Witness Storage Bit MatrixStore

/-- All roots in a constructed layer use its stage and their own row/column.
    The zero layer uses the separate path-key namespace. -/
def familyKey {n : Nat} (layer : Option Nat) (i j : Fin n) : Ref n :=
  match layer with
  | none => .inl (pathKey i j)
  | some k => .inr (k,i,j)

def rootView {n : Nat} (layer : Option Nat) (i j : Fin n) : Weight → Option (Root n)
  | .infinity => none
  | .finite w => some ⟨familyKey layer i j,w⟩

def RootFamily {n : Nat} (layer : Option Nat) (r : Roots n) : Prop :=
  ∀i j : Fin n,rootView layer i j (entries r.matrix i j)=r.cells[i][j]

theorem zero_family {n : Nat} (table : ZeroTable n) : RootFamily none (zeroRoots table) := by
  intro i j
  rw [Roots.matrix,entries_tabulate,zero_roots_cell]
  cases table.paths[i][j] <;> rfl

theorem fresh_family {n : Nat} (k t : Nat) (layer : Layer n) :
    RootFamily (some k) (freshRoots k t layer) := by
  intro i j
  rw [Roots.matrix,entries_tabulate,fresh_roots_cell]
  cases layer[i][j] <;> rfl

/-- A finite score in a uniform root layer determines its reference from its
    stage tag and coordinates. The stage tag is a bounded stored word. -/
def readRoot {q n : Nat} (H : Heap q) (ref : Word q) (tag : Option (Word q)) (dim : Dimension q n)
    (i j : Fin n) : BitWork (Option (Root n)) :=
  let score := readCell H ref dim i j
  ⟨rootView (tag.map Fin.val) i j score.value,score.bitOperations+8*fee q⟩

theorem read_root_cost {q n : Nat} (H : Heap q) (ref : Word q) (tag : Option (Word q))
    (dim : Dimension q n) (i j : Fin n) :
    (readRoot H ref tag dim i j).bitOperations=13*fee q := by
  dsimp only [readRoot]
  rw [read_cell_cost]
  omega

theorem read_root_value {q n : Nat} (H : Heap q) (ref : Word q) (tag : Option (Word q))
    (dim : Dimension q n) (r : Roots n) (rep : MatrixRep H ref dim r.matrix)
    (fam : RootFamily (tag.map Fin.val) r) (i j : Fin n) :
    (readRoot H ref tag dim i j).value=r.cells[i][j] := by
  dsimp only [readRoot]
  rw [read_cell_value H ref dim r.matrix rep]
  exact fam i j

def readProduct {q n : Nat} (H : Heap q) (a b : Word q) (x y : Option (Word q))
    (dim : Dimension q n) (i j : Fin n) : BitWork (Option (ProductPick n)) :=
  let p := argmin H a b dim i j n (Nat.le_refl _)
  match p.value with
  | none => ⟨none,p.bitOperations+20*fee q⟩
  | some (k,w) =>
    let u := readRoot H a x dim i k
    let v := readRoot H b y dim k j
    let out := match u.value,v.value with
      | some ru,some rv => some ⟨k,ru,rv,w⟩
      | _,_ => none
    ⟨out,p.bitOperations+u.bitOperations+v.bitOperations+20*fee q⟩

theorem read_product_value {q n : Nat} (H : Heap q) (a b : Word q) (x y : Option (Word q))
    (dim : Dimension q n) (left right : Roots n)
    (ha : MatrixRep H a dim left.matrix) (hb : MatrixRep H b dim right.matrix)
    (fa : RootFamily (x.map Fin.val) left) (fb : RootFamily (y.map Fin.val) right) (i j : Fin n) :
    (readProduct H a b x y dim i j).value=productPick left right i j := by
  have choice : (argmin H a b dim i j n (Nat.le_refl _)).value=productChoice left right i j := by
    rw [argmin_value H a b dim left.matrix right.matrix ha hb,below_full]
    simp only [productChoice,Roots.matrix,entries_tabulate]
    rfl
  dsimp only [readProduct,productPick]
  rw [choice]
  cases productChoice left right i j with
  | none => rfl
  | some p =>
    rcases p with ⟨k,w⟩
    dsimp only
    rw [read_root_value H a x dim left ha fa,read_root_value H b y dim right hb fb]
    rfl

theorem read_product_cost {q n : Nat} (H : Heap q) (large : 12<2^q)
    (a b : Word q) (x y : Option (Word q)) (dim : Dimension q n) (i j : Fin n) :
    (readProduct H a b x y dim i j).bitOperations≤(30*n+47)*fee q := by
  have scan := argmin_cost H large a b dim i j n (Nat.le_refl _)
  dsimp only [readProduct]
  split
  · simp only [Nat.add_mul,Nat.one_mul] at scan ⊢
    omega
  · dsimp only
    rw [read_root_cost,read_root_cost]
    simp only [Nat.add_mul,Nat.one_mul] at scan ⊢
    omega

end Ohlc.WitnessConstruction

