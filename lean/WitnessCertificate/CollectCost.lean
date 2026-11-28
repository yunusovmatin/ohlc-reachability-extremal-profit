import WitnessCertificate.Collect
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Witness WitnessSchedule WitnessConstruction WitnessFinish MatrixStore

/-- Linear indexed generation. All loop variables are bounded by the
    supplied dimension; one list cell is written per iteration. -/
def fromIndex {α : Type} (n : Nat) (f : Fin n → α) : (k : Nat) → k≤n → List α
  | 0,_ => []
  | k+1,small => f ⟨n-(k+1),by omega⟩ :: fromIndex n f k (by omega)

theorem from_index_eq {α : Type} (n : Nat) (f : Fin n → α) (k : Nat) (small : k≤n) :
    fromIndex n f k small=((List.finRange n).drop (n-k)).map f := by
  induction k with
  | zero => simp [fromIndex,List.drop_eq_nil_of_le]
  | succ k ih =>
    have lt : n-(k+1)<(List.finRange n).length := by rw [List.length_finRange]; omega
    have h := List.drop_eq_getElem_cons (l:=List.finRange n) (i:=n-(k+1)) lt
    change f ⟨n-(k+1),_⟩ :: fromIndex n f k _ = _
    rw [ih _]
    conv => rhs; rw [h]
    simp only [List.map_cons,List.getElem_finRange]
    have eq : n-(k+1)+1=n-k := by omega
    rw [eq]
    rfl

def enumWork (q n : Nat) : BitWork (List (Fin n)) :=
  ⟨fromIndex n id n (Nat.le_refl _),(12*n+4)*fee q⟩

theorem enum_work_value (q n : Nat) : (enumWork q n).value=List.finRange n := by
  simp [enumWork,from_index_eq]

/-- Process one source record at a time. The allowance covers the list
    read, construction, cursors, and the fixed-size record references. -/
def mapWork {α β : Type} (q : Nat) (f : α → BitWork β) : List α → BitWork (List β)
  | [] => ⟨[],4*fee q⟩
  | a::as =>
    let x := f a
    let tail := mapWork q f as
    ⟨x.value::tail.value,x.bitOperations+tail.bitOperations+12*fee q⟩

theorem map_work_value {α β : Type} (q : Nat) (f : α → BitWork β) (l : List α) :
    (mapWork q f l).value=l.map (fun a => (f a).value) := by
  induction l <;> simp_all [mapWork]

theorem map_work_cost {α β : Type} (q : Nat) (f : α → BitWork β) (l : List α) (B : Nat)
    (bound : ∀a∈l,(f a).bitOperations≤B*fee q) :
    (mapWork q f l).bitOperations≤((B+12)*l.length+4)*fee q := by
  induction l with
  | nil => simp [mapWork]
  | cons a as ih =>
    have here := bound a (by simp)
    have next := ih (fun x h => bound x (by simp [h]))
    dsimp only [mapWork,List.length_cons]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at next ⊢
    omega

def appendWork {α : Type} (q : Nat) : List α → List α → BitWork (List α)
  | [],b => ⟨b,4*fee q⟩
  | a::as,b =>
    let r := appendWork q as b
    ⟨a::r.value,r.bitOperations+8*fee q⟩

theorem append_work_value {α : Type} (q : Nat) (a b : List α) :
    (appendWork q a b).value=a++b := by
  induction a <;> simp_all [appendWork]

theorem append_work_cost {α : Type} (q : Nat) (a b : List α) :
    (appendWork q a b).bitOperations=(8*a.length+4)*fee q := by
  induction a with
  | nil => simp [appendWork]
  | cons a as ih =>
    dsimp only [appendWork,List.length_cons]
    rw [ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

def flatWork {α β : Type} (q : Nat) (f : α → BitWork (List β)) : List α → BitWork (List β)
  | [] => ⟨[],4*fee q⟩
  | a::as =>
    let x := f a
    let tail := flatWork q f as
    let z := appendWork q x.value tail.value
    ⟨z.value,x.bitOperations+tail.bitOperations+z.bitOperations+12*fee q⟩

theorem flat_work_value {α β : Type} (q : Nat) (f : α → BitWork (List β)) (l : List α) :
    (flatWork q f l).value=l.flatMap (fun a => (f a).value) := by
  induction l <;> simp_all [flatWork,append_work_value]

theorem flat_work_cost {α β : Type} (q : Nat) (f : α → BitWork (List β)) (l : List α) (B C : Nat)
    (work : ∀a∈l,(f a).bitOperations≤B*fee q) (size : ∀a∈l,(f a).value.length≤C) :
    (flatWork q f l).bitOperations≤((B+8*C+16)*l.length+4)*fee q := by
  induction l with
  | nil => simp [flatWork]
  | cons a as ih =>
    have here := work a (by simp)
    have next := ih (fun x h => work x (by simp [h])) (fun x h => size x (by simp [h]))
    have wide := Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 8 (size a (by simp)))
    dsimp only [flatWork,List.length_cons]
    rw [append_work_cost]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at next ⊢
    omega

def gridWork {n : Nat} {α : Type} (q : Nat) (f : Fin n → Fin n → BitWork α) : BitWork (List α) :=
  let en := enumWork q n
  let body := flatWork q (fun i => mapWork q (f i) en.value) en.value
  ⟨body.value,en.bitOperations+body.bitOperations+8*fee q⟩

theorem grid_work_value {n : Nat} {α : Type} (q : Nat) (f : Fin n → Fin n → BitWork α) :
    (gridWork q f).value=grid (fun i j => (f i j).value) := by
  simp [gridWork,grid,flat_work_value,map_work_value,enum_work_value]

theorem grid_work_cost {n : Nat} {α : Type} (q : Nat) (f : Fin n → Fin n → BitWork α) (B : Nat)
    (bound : ∀i j,(f i j).bitOperations≤B*fee q) :
    (gridWork q f).bitOperations≤((B+20)*(n*n)+32*n+16)*fee q := by
  let en := enumWork q n
  have len : en.value.length=n := by rw [enum_work_value,List.length_finRange]
  have rows (i : Fin n) : (mapWork q (f i) en.value).bitOperations≤((B+12)*n+4)*fee q := by
    have h := map_work_cost q (f i) en.value B (fun j _ => bound i j)
    rwa [len] at h
  have sz (i : Fin n) : (mapWork q (f i) en.value).value.length≤n := by rw [map_work_value,List.length_map,len]; exact Nat.le_refl _
  have cost := flat_work_cost q (fun i => mapWork q (f i) en.value) en.value ((B+12)*n+4) n
    (fun i _ => rows i) (fun i _ => sz i)
  rw [len] at cost
  change (12*n+4)*fee q+(flatWork q (fun i => mapWork q (f i) en.value) en.value).bitOperations+8*fee q≤_
  have p : ((B+12)*n+4+8*n+16)*n+4=(B+20)*(n*n)+20*n+4 := by
    simp only [Nat.add_mul,Nat.mul_assoc]
    omega
  rw [p] at cost
  have s : 32*n=20*n+12*n := by omega
  rw [s]
  simp only [Nat.add_mul] at cost ⊢
  omega

end Ohlc.WitnessCertificate
