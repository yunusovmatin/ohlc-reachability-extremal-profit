import Ohlc.MeasuredPreparation

set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

theorem vertices_work_charge (I : Instance) (C : Cache I) :
    (verticesWork I C).charge ≤
      200*(C.size+1)*(C.critical.length+1)+vertexTailCharge I C := by
  have gen := vertex_work_charge I C
  dsimp only [verticesWork]
  rw [vertex_work_value,unique_work_charge]
  dsimp only [vertexTailCharge]
  simp only [Nat.mul_assoc] at *
  omega

theorem prepare_work_charge (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (prepareWork I C c pad neg vs agree).charge ≤
      400*(C.size+1)*(C.critical.length+1)^2+2*vs.length+6+
      2*(vs.length*vs.length)+(candidates I C c).length*(309*N I+20*vs.length+159) := by
  have gen := candidates_work_charge I C c
  have body := scatter_charge_closed I C c pad vs (candidates I C c)
  dsimp only [prepareWork]
  rw [length_charge,length_value,loop_work_charge,candidates_work_value]
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc] at gen ⊢
  have split : (candidates I C c).length*(309*N I+20*vs.length+159)=
      (candidates I C c).length*(309*N I+20*vs.length+158)+(candidates I C c).length := by
    rw [show 309*N I+20*vs.length+159=(309*N I+20*vs.length+158)+1 by omega,Nat.mul_add,Nat.mul_one]
  rw [split]
  omega

theorem monomial_product (a b m n x : Nat) :
    (m*x^a)*(n*x^b)=(m*n)*x^(a+b) := by
  rw [Nat.pow_add]
  ac_rfl

theorem raise_degree {x : Nat} (hx : 0<x) (m a b : Nat) (ab : a≤b) :
    m*x^a≤m*x^b := Nat.mul_le_mul_left m (Nat.pow_le_pow_right hx ab)

theorem critical_linear (I : Instance) (C : Cache I) : C.critical.length+1≤24*(N I+1) := by
  have h := instance_critical_bound I
  change I.critical.length≤24*N I+3 at h
  rw [C.critical_eq]
  omega

theorem vertices_work_polynomial (I : Instance) (C : Cache I) :
    (verticesWork I C).charge≤20000*(N I+1)^4 := by
  let A := N I+1
  have pos : 0<A := by dsimp [A]; omega
  have s := critical_linear I C
  have gen := Nat.mul_le_mul_left (200*(C.size+1)) s
  rw [C.size_eq] at gen
  have geq : 200*(N I+1)*(24*(N I+1))=4800*A^2 := by
    simpa only [Nat.pow_one,A] using monomial_product 1 1 200 24 A
  rw [geq] at gen
  have g4 := raise_degree pos 4800 2 4 (by decide)
  have f := vertex_tail_charge I C
  have original := vertices_work_charge I C
  rw [C.size_eq] at original
  simp only [Nat.mul_assoc] at original gen
  have a2 : 1≤A^2 := Nat.one_le_pow _ _ pos
  have a4 : 1≤A^4 := Nat.one_le_pow _ _ pos
  have sq : 32*(A*A)+1≤33*A^2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at a2 ⊢; omega
  have square := Nat.mul_le_mul sq sq
  have eqsquare : (33*A^2)*(33*A^2)=1089*A^4 := by
    simpa using monomial_product 2 2 33 33 A
  rw [eqsquare] at square
  have mul8 := Nat.mul_le_mul_left 8 square
  have f3 : (32*(A*A))*(104*A)=3328*A^3 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.mul_one]
    ac_rfl
  change (verticesWork I C).charge≤20000*A^4
  change vertexTailCharge I C≤(32*(A*A))*(104*A)+1+8*((32*(A*A)+1)*(32*(A*A)+1))+10 at f
  rw [f3] at f
  have f4 := raise_degree pos 3328 3 4 (by decide)
  omega

theorem prepare_work_polynomial (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (prepareWork I C c pad neg vs agree).charge≤2000000*(N I+1)^5 := by
  let A := N I+1
  have pos : 0<A := by dsimp [A]; omega
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ pos
  have one3 : 1≤A^3 := Nat.one_le_pow _ _ pos
  have one5 : 1≤A^5 := Nat.one_le_pow _ _ pos
  have a12 : A≤A^2 := Nat.le_pow (by decide : 0<2)
  have n2 : N I≤A^2 := Nat.le_trans (by dsimp [A]; omega) a12
  have v : vs.length≤32*A^2 := by
    rw [agree]
    simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,A] using Efficient.dimension_bound I
  have e : (candidates I C c).length≤1401*A^3 := by
    have old := padded_cubic_bound I c
    rw [←candidates_agree I C c] at old
    have eq : (N I+1)*((N I+1)*(N I+1))=A^3 := by
      simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,A]; ac_rfl
    rw [eq] at old
    omega
  have s := critical_linear I C
  have ss := Nat.pow_le_pow_left s 2
  have gen := Nat.mul_le_mul_left (400*(C.size+1)) ss
  rw [C.size_eq] at gen
  have eqgen : 400*(N I+1)*(24*(N I+1))^2=230400*A^3 := by
    calc
      _=(400*A^1)*(576*A^2) := by
        rw [←monomial_product 1 1 24 24 A]
        simp only [Nat.pow_one,Nat.pow_two,A]
      _=_ := monomial_product 1 2 400 576 A
  rw [eqgen] at gen
  have vv := Nat.mul_le_mul v v
  rw [monomial_product 2 2 32 32 A] at vv
  have two := Nat.mul_le_mul_left 2 vv
  have width : 309*N I+20*vs.length+159≤1108*A^2 := by
    have h1 := Nat.mul_le_mul_left 309 n2
    have h2 := Nat.mul_le_mul_left 20 v
    omega
  have body := Nat.mul_le_mul e width
  rw [monomial_product 3 2 1401 1108 A] at body
  have g5 := raise_degree pos 230400 3 5 (by decide)
  have v5 := raise_degree pos 64 2 5 (by decide)
  have q5 := raise_degree pos 2048 4 5 (by decide)
  have bound := prepare_work_charge I C c pad neg vs agree
  rw [C.size_eq] at bound
  change (prepareWork I C c pad neg vs agree).charge≤2000000*A^5
  simp only [Nat.reduceAdd,Nat.reduceMul] at two body
  simp only [Nat.mul_assoc] at bound gen two
  omega

end Arithmetic
end Ohlc
