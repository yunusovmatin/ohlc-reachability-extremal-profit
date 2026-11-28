import Ohlc.PreparationGenerationRoot

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

inductive IntOp where
  | add | sub | high | low

def intApply : IntOp → Int → Int → Int
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .high,x,y => max x y
  | .low,x,y => min x y

inductive Expr where
  | lit (x : Int)
  | bin (op : IntOp) (left right : Expr)

def exprValue : Expr → Int
  | .lit x => x
  | .bin op x y => intApply op (exprValue x) (exprValue y)

/-- Executed scalar operands and results, including copies of literals. -/
def exprTrace : Expr → List Int
  | .lit x => [x]
  | .bin op x y => intApply op (exprValue x) (exprValue y)::(exprTrace x++exprTrace y)

def exprRadius : Expr → Nat
  | .lit x => x.natAbs
  | .bin _ x y => exprRadius x+exprRadius y

def exprNodes : Expr → Nat
  | .lit _ => 1
  | .bin _ x y => exprNodes x+exprNodes y+1

/-- Construction, field reads/copies, primitive work and result copying are charged.
    The syntax tree is a proved value-equivalent eager implementation replacement. -/
def exprBits (a : Nat) : Expr → BitWork Int
  | .lit x => ⟨x,4*intFieldBits x+12*a+32⟩
  | .bin op x y =>
      let left := exprBits a x
      let right := exprBits a y
      let answer := intApply op left.value right.value
      ⟨answer,left.bitOperations+right.bitOperations+
        school (intWidth left.value) (intWidth right.value)+4*intFieldBits answer+12*a+32⟩

theorem expr_bits_value (a : Nat) (e : Expr) : (exprBits a e).value=exprValue e := by
  induction e with
  | lit x => rfl
  | bin op x y hx hy => simp only [exprBits,exprValue,hx,hy]

theorem int_apply_abs (op : IntOp) (x y : Int) :
    (intApply op x y).natAbs≤x.natAbs+y.natAbs := by
  cases op with
  | add => exact Int.natAbs_add_le x y
  | sub => exact Int.natAbs_sub_le x y
  | high => by_cases h : x≤y <;> simp [intApply,Int.max_def,h] <;> omega
  | low => by_cases h : x≤y <;> simp [intApply,Int.min_def,h] <;> omega

theorem expr_value_abs (e : Expr) : (exprValue e).natAbs≤exprRadius e := by
  induction e with
  | lit x => exact Nat.le_refl _
  | bin op x y hx hy =>
    have h := int_apply_abs op (exprValue x) (exprValue y)
    dsimp only [exprValue,exprRadius]
    omega

theorem expr_value_in_trace (e : Expr) : exprValue e∈exprTrace e := by
  cases e <;> exact List.mem_cons_self

theorem expr_trace_abs (e : Expr) (x : Int) (hx : x∈exprTrace e) : x.natAbs≤exprRadius e := by
  induction e with
  | lit y => have eq : x=y := by simpa only [exprTrace,List.mem_cons,List.not_mem_nil,or_false] using hx
             subst x; exact Nat.le_refl _
  | bin op l r hl hr =>
    rcases List.mem_cons.mp hx with eq | tail
    · subst x; exact expr_value_abs (.bin op l r)
    · rcases List.mem_append.mp tail with left | right
      · have h := hl left; dsimp only [exprRadius]; omega
      · have h := hr right; dsimp only [exprRadius]; omega

theorem expr_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (e : Expr)
    (fit : ∀x∈exprTrace e,intWidth x≤w) :
    (exprBits a e).bitOperations≤200*exprNodes e*w^2 := by
  have sq := square_controls w positive
  induction e with
  | lit x =>
    have hx := fit x (by exact List.mem_cons_self)
    dsimp only [exprBits,intFieldBits,exprNodes]
    omega
  | bin op l r hl hr =>
    have lf : ∀x∈exprTrace l,intWidth x≤w := fun x hx => fit x (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
    have rf : ∀x∈exprTrace r,intWidth x≤w := fun x hx => fit x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
    have lb := hl lf
    have rb := hr rf
    have lw := lf _ (expr_value_in_trace l)
    have rw := rf _ (expr_value_in_trace r)
    have aw := fit _ List.mem_cons_self
    have opb := school_linear_bound _ _ w positive lw rw
    dsimp only [exprBits]
    simp only [expr_bits_value,intFieldBits,exprNodes,Nat.add_mul,Nat.mul_add] at lb rb ⊢
    omega

theorem radius_width (b : Nat) (e : Expr) (radius : exprRadius e≤8*(2^b)) :
    ∀x∈exprTrace e,intWidth x≤b+6 := by
  intro x hx
  have bound := expr_trace_abs e x hx
  have power : 2^(b+2)=4*(2^b) := by rw [Nat.pow_add]; simp only [Nat.reducePow]; omega
  have width := small_price_width x (b+2) (by rw [power]; omega)
  omega

end EagerBit
end Ohlc
