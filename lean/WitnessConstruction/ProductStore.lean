import WitnessConstruction.ProductCell
import WitnessConstruction.PathTable
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
namespace Ohlc.WitnessConstruction
open Tropical Efficient Witness Storage Bit MatrixStore

def middleWeight {n : Nat} (pick : Option (Fin n×Int)) : Weight :=
  pathIndexWeight (pick.map (fun (k,w) => (some k,w)))

def middleField {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (i j : Fin n) : BitWork (Wire q) :=
  let pick := argmin H a b dim i j n (Nat.le_refl _)
  ⟨pathWire large dim (pick.value.map (fun (k,w) => (some k,w))),pick.bitOperations+8*fee q⟩

theorem middle_field_bound {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (i j : Fin n) : (middleField H large a b dim i j).bitOperations≤(30*n+9)*fee q := by
  have scan := argmin_cost H large a b dim i j n (Nat.le_refl _)
  dsimp only [middleField]
  simp only [Nat.add_mul,Nat.one_mul] at scan ⊢
  omega

def storeMiddle {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) : Action q (Word q) :=
  materialise H large dim room (middleField H large a b dim)

theorem store_middle_rep {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q)
    (left right : Roots n) (ar : MatrixRep H a dim left.matrix) (br : MatrixRep H b dim right.matrix) :
    let m := storeMiddle H large a b dim room
    MatrixRep m.heap m.value dim (tabulate (fun i j => middleWeight (productChoice left right i j))) := by
  have val (i j : Fin n) : decodeWire (middleField H large a b dim i j).value=
      middleWeight (productChoice left right i j) := by
    dsimp only [middleField,middleWeight]
    rw [path_wire_value,argmin_value H a b dim left.matrix right.matrix ar br,below_full]
    simp only [productChoice,Roots.matrix,entries_tabulate]
    rfl
  have rep := materialise_rep H large dim room (middleField H large a b dim)
  simp only [val] at rep
  exact rep

theorem store_middle_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) :
    (storeMiddle H large a b dim room).bitOperations≤160*(n+1)^3*fee q := by
  have cost := materialise_cost H large dim room (middleField H large a b dim)
    ((30*n+9)*fee q) (middle_field_bound H large a b dim)
  change (storeMiddle H large a b dim room).bitOperations≤_ at cost
  apply Nat.le_trans cost
  grind

theorem store_middle_next {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q)
    (dim : Dimension q n) (room : H.next+2*n+1<2^q) :
    (storeMiddle H large a b dim room).heap.next=H.next+2*n+1 :=
  materialise_next H large dim room _

attribute [local irreducible] MatrixStore.product storeMiddle

/-- One stored multiplication and its selected intermediate table. Each dense
    table gets fresh rows. Input score rows and their root families are shared. -/
def storeProduct {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+4*n+2<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value) :
    Action q (Word q×Word q) :=
  let z := product H large a b dim (by omega) fits
  let m := storeMiddle z.heap large a b dim (by dsimp only [z]; rw [product_next]; omega)
  ⟨(z.value,m.value),m.heap,z.bitOperations+m.bitOperations+12*fee q⟩

theorem middle_frame {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+2*n+1<2^q) :
    let out := storeMiddle H large a b dim room
    Extension H out.heap ∧ out.heap.next=H.next+2*n+1 ∧
    out.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 := by
  unfold storeMiddle
  exact ⟨materialise_extension H large dim room _,materialise_next H large dim room _,
    materialise_words H large dim room _⟩

theorem store_product_charge (n F a b : Nat) (ha : a≤200*(n+1)^3*F) (hb : b≤160*(n+1)^3*F) :
    a+b+12*F≤400*(n+1)^3*F := by
  have pos : 1≤(n+1)^3 := Nat.one_le_pow _ _ (by omega)
  have up := Nat.mul_le_mul_right F (Nat.mul_le_mul_left 12 pos)
  simp only [Nat.mul_one,Nat.mul_assoc] at *
  omega

theorem store_product_root {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q) (dim : Dimension q n)
    (room : H.next+4*n+2<2^q) (fits : ∀i j,Fits q (dot H a b dim i j n (Nat.le_refl _)).value)
    (left right : Roots n) (ar : MatrixRep H a dim left.matrix) (br : MatrixRep H b dim right.matrix) :
    let out := storeProduct H large a b dim room fits
    MatrixRep out.heap out.value.1 dim (denseProduct left.matrix right.matrix) ∧
    MatrixRep out.heap out.value.2 dim (tabulate (fun i j => middleWeight (productChoice left right i j))) ∧
    Extension H out.heap ∧ out.heap.next=H.next+4*n+2 ∧
    out.heap.allocatedWords=H.allocatedWords+2*(n*(2*n+6)+n+2) ∧
    out.bitOperations≤400*(n+1)^3*fee q := by
  let z := product H large a b dim (show H.next+2*n+1<2^q by omega) fits
  have zn : z.heap.next=H.next+2*n+1 := product_next H large a b dim _ fits
  have zw : z.heap.allocatedWords=H.allocatedWords+n*(2*n+6)+n+2 := product_words H large a b dim _ fits
  have ze : Extension H z.heap := product_extension H large a b dim _ fits
  have zc : z.bitOperations≤200*(n+1)^3*fee q := product_cost H large a b dim _ fits
  have zr := product_rep H large a b dim (show H.next+2*n+1<2^q by omega) fits left.matrix right.matrix ar br
  rw [NumericalBit.product_value,Total.product_work_value] at zr
  let mr : z.heap.next+2*n+1<2^q := by omega
  let m := storeMiddle z.heap large a b dim mr
  have m1 := store_middle_rep z.heap large a b dim mr left right
    (matrix_rep_extension ze a dim left.matrix ar) (matrix_rep_extension ze b dim right.matrix br)
  have mf := middle_frame z.heap large a b dim mr
  have mc := store_middle_cost z.heap large a b dim mr
  dsimp only [storeProduct]
  exact ⟨matrix_rep_extension mf.1 z.value dim _ zr,m1,extension_trans ze mf.1,
    by change m.heap.next=_; have h := mf.2.1; change m.heap.next=_ at h; omega,
    by change m.heap.allocatedWords=_; have h := mf.2.2; change m.heap.allocatedWords=_ at h; omega,
    store_product_charge n (fee q) z.bitOperations m.bitOperations zc mc⟩

def readJoin {q n : Nat} (H : Heap q) (z m : Word q) (x y : Option (Word q)) (count : Word q)
    (dim : Dimension q n) (i j : Fin n) : BitWork (Option (Witness.Node n (Ref n))) :=
  let middle := readCell H m dim i j
  let score := readCell H z dim i j
  let node :=
    match middle.value,score.value with
    | .finite (.ofNat k),.finite w =>
      if h : k<n then some ⟨i,j,count.val,w,.join
        (familyKey (x.map Fin.val) i ⟨k,h⟩) (familyKey (y.map Fin.val) ⟨k,h⟩ j)⟩
      else none
    | _,_ => none
  ⟨node,middle.bitOperations+score.bitOperations+16*fee q⟩

theorem read_join_cost {q n : Nat} (H : Heap q) (z m : Word q) (x y : Option (Word q)) (count : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (readJoin H z m x y count dim i j).bitOperations=26*fee q := by
  dsimp only [readJoin]
  rw [read_cell_cost,read_cell_cost]
  omega

theorem read_join_exact {q n : Nat} (H : Heap q) (z m : Word q) (x y : Option (Word q)) (count : Word q)
    (dim : Dimension q n) (left right : Roots n)
    (zx : MatrixRep H z dim (denseProduct left.matrix right.matrix))
    (mx : MatrixRep H m dim (tabulate (fun i j => middleWeight (productChoice left right i j))))
    (fx : RootFamily (x.map Fin.val) left) (fy : RootFamily (y.map Fin.val) right)
    (t : count.val=left.count+right.count) (i j : Fin n) :
    (readJoin H z m x y count dim i j).value=(productLayer left right)[i][j] := by
  dsimp only [readJoin]
  rw [read_cell_value _ _ _ _ mx,entries_tabulate,read_cell_value _ _ _ _ zx,
    ←product_choice_numeric,product_layer_cell]
  cases pick : productChoice left right i j with
  | none => simp [middleWeight,pathIndexWeight,pickWeight,productPick,pick]
  | some p =>
    rcases p with ⟨k,w⟩
    have val := (select_member (productTerm left right i j) (List.finRange n) k w pick).2
    have leftRoot := fx i k
    have rightRoot := fy k j
    rw [Roots.matrix,entries_tabulate] at leftRoot rightRoot
    simp only [Fin.getElem_fin] at leftRoot rightRoot
    cases L : left.cells[i.val][k.val] with
    | none => simp [productTerm,L,rootWeight,times] at val
    | some l =>
      cases R : right.cells[k.val][j.val] with
      | none => simp [productTerm,R,rootWeight,times] at val
      | some r =>
        have lx : familyKey (x.map Fin.val) i k=l.reference := by
          rw [L] at leftRoot
          exact congrArg Root.reference (Option.some.inj leftRoot)
        have rx : familyKey (y.map Fin.val) k j=r.reference := by
          rw [R] at rightRoot
          exact congrArg Root.reference (Option.some.inj rightRoot)
        simp [middleWeight,pathIndexWeight,pathOrdinal,pickWeight,k.isLt,t,productPick,pick,L,R,lx,rx]

end Ohlc.WitnessConstruction

