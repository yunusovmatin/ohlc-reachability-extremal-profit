import Ohlc.EvaluationFront

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

def finLoop (n : Nat) : (r : Nat) → r≤n → List (Fin n) → Work (List (Fin n))
  | 0,_,acc => ⟨acc,1⟩
  | r+1,h,acc =>
    let tail := finLoop n r (by omega) (⟨r,by omega⟩::acc)
    ⟨tail.value,tail.charge+4⟩

theorem fin_loop_map (n r : Nat) (h : r≤n) (acc : List (Fin n)) :
    (finLoop n r h acc).value.map Fin.val=List.range.loop r (acc.map Fin.val) := by
  induction r generalizing acc with
  | zero => rfl
  | succ r ih => simp only [finLoop,List.map_cons,List.range.loop,ih]

theorem fin_loop_charge (n r : Nat) (h : r≤n) (acc : List (Fin n)) :
    (finLoop n r h acc).charge=4*r+1 := by
  induction r generalizing acc with
  | zero => rfl
  | succ r ih => simp only [finLoop,ih]; omega

def finWork (n : Nat) : Work (List (Fin n)) := finLoop n n (Nat.le_refl _) []

theorem fin_range_map (n : Nat) : (List.finRange n).map Fin.val=List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj; simp

theorem fin_work_value (n : Nat) : (finWork n).value=List.finRange n := by
  apply (List.map_inj_right (fun x y eq => Fin.ext eq)).mp
  rw [fin_range_map]
  exact fin_loop_map n n (Nat.le_refl _) []

theorem fin_work_charge (n : Nat) : (finWork n).charge=4*n+1 := fin_loop_charge n n _ []

theorem fin_work_length (n : Nat) : (finWork n).value.length=n := by
  rw [fin_work_value,List.length_finRange]

def readWork {n : Nat} (A : Dense n) (i j : Fin n) : Work Weight := ⟨entries A i j,5⟩
def chooseWork (a b : Weight) : Work Weight := ⟨choose a b,8⟩
def timesWork (a b : Weight) : Work Weight := ⟨times a b,8⟩
def negateWork (a : Weight) : Work Weight := ⟨negate a,8⟩

def arrayLoop {α : Type} : List α → Array α → Work (Array α)
  | [],acc => ⟨acc,1⟩
  | x::xs,acc =>
    let next := acc.push x
    let tail := arrayLoop xs next
    ⟨tail.value,tail.charge+4⟩

theorem array_loop_value {α : Type} (xs : List α) (acc : Array α) :
    (arrayLoop xs acc).value=xs.toArrayAux acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [arrayLoop,List.toArrayAux,ih]

theorem array_loop_charge {α : Type} (xs : List α) (acc : Array α) :
    (arrayLoop xs acc).charge=4*xs.length+1 := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih => simp only [arrayLoop,ih,List.length_cons]; omega

def arrayWork {α : Type} (xs : List α) (capacity : Nat) : Work (Array α) :=
  let result := arrayLoop xs (Array.mkEmpty capacity)
  ⟨result.value,result.charge+1⟩

theorem array_work_value {α : Type} (xs : List α) (capacity : Nat) :
    (arrayWork xs capacity).value=xs.toArray := by
  apply Array.ext'
  simp only [arrayWork,array_loop_value,Array.toArrayAux_eq]
  simp

theorem array_work_charge {α : Type} (xs : List α) (capacity : Nat) :
    (arrayWork xs capacity).charge=4*xs.length+2 := by
  simp only [arrayWork,array_loop_charge]

/-- The measured maps perform all cell callbacks. Conversion materialises the
    row with one list-to-array pass; its allowance is 4 per cell and 2 at exit. -/
def rowWork {n : Nat} (f : Fin n → Work Weight) (indices : List (Fin n))
    (complete : indices=List.finRange n) : Work (Vector Weight n) :=
  let cells := mapWork f indices
  let size := lengthWork cells.value
  let packed := arrayWork cells.value size.value
  let vector : Vector Weight n := ⟨packed.value,by
    dsimp only [packed,cells]
    simp only [array_work_value,List.size_toArray,map_value,List.length_map,complete,List.length_finRange]⟩
  ⟨vector,cells.charge+size.charge+packed.charge⟩

theorem row_work_value {n : Nat} (f : Fin n → Work Weight) (indices : List (Fin n))
    (complete : indices=List.finRange n) :
    (rowWork f indices complete).value=Vector.ofFn (fun i => (f i).value) := by
  apply Vector.ext
  intro i hi
  simp [rowWork,array_work_value,map_value,complete]

theorem row_work_charge {n : Nat} (f : Fin n → Work Weight) (indices : List (Fin n))
    (complete : indices=List.finRange n) (m : Nat) (hf : ∀i,(f i).charge≤m) :
    (rowWork f indices complete).charge≤n*(m+9)+4 := by
  have body := map_charge f indices m (fun i _ => hf i)
  have len : indices.length=n := by rw [complete,List.length_finRange]
  dsimp only [rowWork]
  rw [array_work_charge]
  rw [length_charge,map_value,List.length_map,len]
  rw [len] at body
  simp only [Nat.mul_add] at body ⊢
  omega

def matrixWork {n : Nat} (f : Fin n → Fin n → Work Weight) : Work (Dense n) :=
  let indices := finWork n
  let rows := mapWork (fun i => rowWork (f i) indices.value (fin_work_value n)) indices.value
  let size := lengthWork rows.value
  let packed := arrayWork rows.value size.value
  let matrix : Dense n := ⟨packed.value,by
    dsimp only [packed,rows,indices]
    simp only [array_work_value,List.size_toArray,map_value,List.length_map,fin_work_length]⟩
  ⟨matrix,indices.charge+rows.charge+size.charge+packed.charge+2⟩

theorem matrix_work_value {n : Nat} (f : Fin n → Fin n → Work Weight) :
    (matrixWork f).value=tabulate (fun i j => (f i j).value) := by
  apply Vector.ext
  intro i hi
  simp [matrixWork,array_work_value,map_value,fin_work_value,row_work_value,tabulate]

theorem matrix_work_charge {n : Nat} (f : Fin n → Fin n → Work Weight) (m : Nat)
    (hf : ∀i j,(f i j).charge≤m) :
    (matrixWork f).charge≤n*(n*(m+9))+17*n+7 := by
  have rows := map_charge (fun i => rowWork (f i) (finWork n).value (fin_work_value n))
    (finWork n).value (n*(m+9)+4) (fun i _ => row_work_charge (f i) _ _ m (hf i))
  rw [fin_work_length] at rows
  dsimp only [matrixWork]
  rw [array_work_charge]
  rw [fin_work_charge,length_charge,map_value,List.length_map,fin_work_length]
  simp only [Nat.mul_add] at rows ⊢
  omega

end Total
end Ohlc
