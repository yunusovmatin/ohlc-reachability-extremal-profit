import Ohlc.MeasuredBounds

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

def vertexAt (vs : List Vertex) (i : Nat) (valid : i<vs.length) : Work Vertex :=
  match vs,i with
  | [],_ => False.elim (by simpa using valid)
  | v::_,0 => ⟨v,2⟩
  | _::tail,i+1 =>
      let rest := vertexAt tail i (by simpa using valid)
      ⟨rest.value,rest.charge+3⟩

theorem vertex_at_value (vs : List Vertex) (i : Nat) (valid : i<vs.length) :
    (vertexAt vs i valid).value=vs[i] := by
  induction vs generalizing i with
  | nil => exact False.elim (by simpa using valid)
  | cons v tail ih => cases i <;> simp [vertexAt,ih]

theorem vertex_at_charge (vs : List Vertex) (i : Nat) (valid : i<vs.length) :
    (vertexAt vs i valid).charge=3*i+2 := by
  induction vs generalizing i with
  | nil => exact False.elim (by simpa using valid)
  | cons v tail ih => cases i <;> simp [vertexAt,ih,Nat.mul_add,Nat.add_assoc]

def labelWork (I : Instance) (C : Cache I) (vs : List Vertex) (i : Fin vs.length) : Work Nat :=
  let v := vertexAt vs i.val i.isLt
  ⟨rankValue I C v.value,v.charge+4⟩

theorem label_work_value (I : Instance) (C : Cache I) (vs : List Vertex) (i : Fin vs.length) :
    (labelWork I C vs i).value=rankValue I C vs[i.val] := by
  simp only [labelWork,vertex_at_value]

theorem label_work_charge (I : Instance) (C : Cache I) (vs : List Vertex) (i : Fin vs.length) :
    (labelWork I C vs i).charge≤3*vs.length+6 := by
  simp only [labelWork,vertex_at_charge]
  have lt := i.isLt
  omega

/-- Vector.ofFn visits each finite index once. The charge also includes its index
    traversal, allocation, and the list length used to obtain the dimension. -/
def ranksWork (I : Instance) (C : Cache I) (vs : List Vertex) : Work (Vector Nat vs.length) :=
  let size := lengthWork vs
  ⟨Vector.ofFn (fun i => (labelWork I C vs i).value),
    size.charge+natSum (List.finRange vs.length) (fun i => (labelWork I C vs i).charge)+4*size.value+3⟩

theorem ranks_work_value (I : Instance) (C : Cache I) (vs : List Vertex) :
    (ranksWork I C vs).value=Preparation.ranks I C vs := by
  simp only [ranksWork,Preparation.ranks,label_work_value]
  rfl

theorem ranks_work_charge (I : Instance) (C : Cache I) (vs : List Vertex) :
    (ranksWork I C vs).charge≤3*(vs.length*vs.length)+12*vs.length+4 := by
  have loop := nat_sum_bound (List.finRange vs.length)
    (fun i => (labelWork I C vs i).charge) (3*vs.length+6)
    (fun i _ => label_work_charge I C vs i)
  simp only [List.length_finRange] at loop
  dsimp only [ranksWork]
  rw [length_value,length_charge]
  simp only [Nat.mul_add,Nat.mul_left_comm vs.length 3 vs.length] at loop
  omega

end Arithmetic
end Ohlc
