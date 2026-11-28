import Ohlc.TotalProduct

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

def insertWork {n : Nat} (labels : Vector Nat n) (x : Fin n) : List (Fin n) → Work (List (Fin n))
  | [] => ⟨[x],3⟩
  | y::ys =>
    if labels[x]≤labels[y] then ⟨x::y::ys,8⟩ else
      let rest := insertWork labels x ys
      ⟨y::rest.value,rest.charge+8⟩

theorem insert_work_value {n : Nat} (labels : Vector Nat n) (x : Fin n) (xs : List (Fin n)) :
    (insertWork labels x xs).value=Efficient.insertRank (fun i => labels[i]) x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => simp only [insertWork,Efficient.insertRank]; split <;> simp only [ih]

theorem insert_work_charge {n : Nat} (labels : Vector Nat n) (x : Fin n) (xs : List (Fin n)) :
    (insertWork labels x xs).charge≤8*xs.length+3 := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih => simp only [insertWork,List.length_cons]; split <;> dsimp only <;> omega

def sortWork {n : Nat} (labels : Vector Nat n) : List (Fin n) → Work (List (Fin n))
  | [] => ⟨[],1⟩
  | x::xs =>
    let tail := sortWork labels xs
    let result := insertWork labels x tail.value
    ⟨result.value,tail.charge+result.charge+2⟩

theorem sort_work_value {n : Nat} (labels : Vector Nat n) (xs : List (Fin n)) :
    (sortWork labels xs).value=Efficient.sortRank (fun i => labels[i]) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sortWork,insert_work_value,Efficient.sortRank,ih]

theorem sort_work_charge {n : Nat} (labels : Vector Nat n) (xs : List (Fin n)) :
    (sortWork labels xs).charge≤20*(xs.length+1)^2 := by
  induction xs with
  | nil => change 1≤20; omega
  | cons x xs ih =>
    have insert := insert_work_charge labels x (sortWork labels xs).value
    rw [sort_work_value,Efficient.sort_length] at insert
    dsimp only [sortWork]
    rw [sort_work_value]
    simp only [List.length_cons,Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul] at ih ⊢
    omega

def columnWork {n : Nat} (A D : Dense n) (k i : Fin n) (indices : List (Fin n)) : Work Weight :=
  let dot := dotWork D A i k indices
  let choice := chooseWork (if i=k then .finite 0 else .infinity) dot.value
  ⟨choice.value,dot.charge+choice.charge+6⟩

theorem column_work_value {n : Nat} (A D : Dense n) (k i : Fin n) :
    (columnWork A D k i (finWork n).value).value=Efficient.columnValue A D k i := by
  simp only [columnWork,chooseWork,dot_work_value,fin_work_value,Efficient.columnValue]
  rfl

theorem column_work_charge {n : Nat} (A D : Dense n) (k i : Fin n) :
    (columnWork A D k i (finWork n).value).charge=30*n+15 := by
  simp only [columnWork,chooseWork,dot_work_charge,fin_work_length]

def fillWork {n : Nat} (A D : Dense n) (k : Fin n) : Work (Dense n) :=
  let indices := finWork n
  let column := rowWork (fun i => columnWork A D k i indices.value) indices.value (fin_work_value n)
  let result := matrixWork (fun i j => if j=k then ⟨column.value[i],5⟩ else
    let old := readWork D i j
    ⟨old.value,old.charge+2⟩)
  ⟨result.value,indices.charge+column.charge+result.charge+5⟩

theorem fill_work_value {n : Nat} (A D : Dense n) (k : Fin n) :
    (fillWork A D k).value=Efficient.fillColumn A D k := by
  simp only [fillWork,matrix_work_value,row_work_value,Efficient.fillColumn]
  congr 1
  funext i j
  split <;> simp [column_work_value,readWork]

theorem fill_work_charge {n : Nat} (A D : Dense n) (k : Fin n) :
    (fillWork A D k).charge≤100*(n+1)^2 := by
  have column := row_work_charge (fun i => columnWork A D k i (finWork n).value)
    _ (fin_work_value n) (30*n+15) (fun i => by rw [column_work_charge]; exact Nat.le_refl _)
  have copied := matrix_work_charge (fun i j => if j=k then
      (⟨(rowWork (fun i => columnWork A D k i (finWork n).value) (finWork n).value (fin_work_value n)).value[i],5⟩ : Work Weight)
      else let old := readWork D i j; ⟨old.value,old.charge+2⟩) 7
    (fun i j => by by_cases eq : j=k <;> simp [eq,readWork])
  dsimp only [fillWork]
  rw [fin_work_charge]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at column copied ⊢
  have cm : n*(30*n)=30*(n*n) := by ac_rfl
  rw [coefficient_two n 7,coefficient_two n 9] at copied
  simp only [cm] at column
  omega

def processWork {n : Nat} (A : Dense n) : List (Fin n) → Dense n → Work (Dense n)
  | [],D => ⟨D,1⟩
  | k::ks,D =>
    let next := fillWork A D k
    let tail := processWork A ks next.value
    ⟨tail.value,next.charge+tail.charge+3⟩

theorem process_work_value {n : Nat} (A : Dense n) (xs : List (Fin n)) (D : Dense n) :
    (processWork A xs D).value=Efficient.process A xs D := by
  induction xs generalizing D with
  | nil => rfl
  | cons k ks ih => simp only [processWork,Efficient.process,ih,fill_work_value]

theorem process_work_charge {n : Nat} (A : Dense n) (xs : List (Fin n)) (D : Dense n) :
    (processWork A xs D).charge≤xs.length*(100*(n+1)^2+3)+1 := by
  induction xs generalizing D with
  | nil => simp [processWork]
  | cons k ks ih =>
    have head := fill_work_charge A D k
    have tail := ih (fillWork A D k).value
    dsimp only [processWork]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def closureWork {n : Nat} (A : Dense n) (labels : Vector Nat n) : Work (Dense n) :=
  let indices := finWork n
  let sorted := sortWork labels indices.value
  let empty := emptyWork n
  let result := processWork A sorted.value empty.value
  ⟨result.value,indices.charge+sorted.charge+empty.charge+result.charge+4⟩

theorem closure_work_value {n : Nat} (A : Dense n) (labels : Vector Nat n) :
    (closureWork A labels).value=Efficient.closure A (fun i => labels[i]) := by
  simp only [closureWork,process_work_value,sort_work_value,fin_work_value,empty_work_value,Efficient.closure]

theorem closure_work_charge {n : Nat} (A : Dense n) (labels : Vector Nat n) :
    (closureWork A labels).charge≤200*(n+1)^3 := by
  have sorting := sort_work_charge labels (finWork n).value
  rw [fin_work_length] at sorting
  have init := empty_work_charge n
  have body := process_work_charge A (sortWork labels (finWork n).value).value (emptyWork n).value
  rw [sort_work_value,Efficient.sort_length,fin_work_length] at body
  dsimp only [closureWork]
  rw [fin_work_charge]
  rw [sort_work_value]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at sorting init body ⊢
  have cm : n*(100*(n*n))=100*(n*(n*n)) := by ac_rfl
  have cm2 : n*(100*n)=100*(n*n) := by ac_rfl
  simp only [Nat.mul_one,cm,cm2] at body sorting init ⊢
  omega

end Total
end Ohlc
