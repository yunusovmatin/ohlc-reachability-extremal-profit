import Ohlc.TotalPower

set_option autoImplicit false
namespace Ohlc
namespace Total
open Preparation Weighted Tropical Arithmetic

def coreWork {n : Nat} (A U : Dense n) (labels : Vector Nat n) (start finish : Fin n) (t : Nat) : Work Weight :=
  let zero := closureWork A labels
  let result := resourceWork zero.value U t
  let answer := readWork result.value start finish
  ⟨answer.value,zero.charge+result.charge+answer.charge⟩

def sizedWork (I : Instance) (c : Component) (q : PreparedQuery I c)
    (n : Nat) (same : n=q.vertices.length) (t : Nat) : Work Weight :=
  let eq := same.symm
  let A := cast (congrArg Dense eq) q.matrices.zero
  let U := cast (congrArg Dense eq) q.matrices.one
  let labels := q.labels.cast eq
  let start := Fin.cast eq q.start
  let finish := Fin.cast eq q.finish
  coreWork A U labels start finish t

theorem sized_work_eq (I : Instance) (c : Component) (q : PreparedQuery I c)
    (n : Nat) (same : n=q.vertices.length) (t : Nat) :
    sizedWork I c q n same t=coreWork q.matrices.zero q.matrices.one q.labels q.start q.finish t := by
  cases same
  rfl

def scalarWork (I : Instance) (c : Component) (q : PreparedQuery I c) (t : Nat) : Work Weight :=
  let size := lengthWork q.vertices
  let core := sizedWork I c q size.value (length_value q.vertices) t
  ⟨core.value,size.charge+core.charge+12⟩

theorem scalar_work_value (I : Instance) (c : Component) (q : PreparedQuery I c) (t : Nat) :
    (scalarWork I c q t).value=preparedScalar I c q t := by
  simp only [scalarWork,sized_work_eq,coreWork,
    closure_work_value,resource_work_value,readWork,preparedScalar]

theorem scalar_work_charge (I : Instance) (c : Component) (q : PreparedQuery I c) (t : Nat) :
    (scalarWork I c q t).charge≤1000*(q.vertices.length+1)^3*(binaryDepth t+1) := by
  let n := q.vertices.length
  have closure := closure_work_charge q.matrices.zero q.labels
  have power := resource_work_charge (closureWork q.matrices.zero q.labels).value q.matrices.one t
  have pos : 0<n+1 := by omega
  have one : 1≤(n+1)^3 := Nat.one_le_pow _ _ pos
  have linear : n≤(n+1)^3 := Nat.le_trans (by omega : n≤n+1) (Nat.le_pow (by decide : 0<3))
  dsimp only [scalarWork]
  simp only [length_charge,sized_work_eq,coreWork,readWork]
  change (2*n+1)+((closureWork q.matrices.zero q.labels).charge+
    (resourceWork (closureWork q.matrices.zero q.labels).value q.matrices.one t).charge+
    5)+12≤1000*(n+1)^3*(binaryDepth t+1)
  change (closureWork q.matrices.zero q.labels).charge≤200*(n+1)^3 at closure
  change (resourceWork (closureWork q.matrices.zero q.labels).value q.matrices.one t).charge≤600*(n+1)^3*(binaryDepth t+1) at power
  simp only [Nat.mul_add,Nat.mul_one,Nat.mul_assoc] at power ⊢
  omega

end Total
end Ohlc
