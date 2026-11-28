import Ohlc.EagerScalar

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

inductive Compare where
  | le | lt | eq

def intCompare : Compare → Int → Int → Bool
  | .le,x,y => decide (x≤y)
  | .lt,x,y => decide (x<y)
  | .eq,x,y => decide (x=y)

def natCompare : Compare → Nat → Nat → Bool
  | .le,x,y => decide (x≤y)
  | .lt,x,y => decide (x<y)
  | .eq,x,y => decide (x=y)

inductive Test where
  | lit (x : Bool)
  | ints (op : Compare) (left right : Expr)
  | nats (op : Compare) (left right : Nat)
  | both (left right : Test)
  | either (left right : Test)

def testValue : Test → Bool
  | .lit x => x
  | .ints op l r => intCompare op (exprValue l) (exprValue r)
  | .nats op l r => natCompare op l r
  | .both l r => testValue l && testValue r
  | .either l r => testValue l || testValue r

def testInts : Test → List Int
  | .lit _ | .nats _ _ _ => []
  | .ints _ l r => exprTrace l++exprTrace r
  | .both l r | .either l r => testInts l++testInts r

def testNats : Test → List Nat
  | .lit _ | .ints _ _ _ => []
  | .nats _ l r => [l,r]
  | .both l r | .either l r => testNats l++testNats r

def testRadius : Test → Nat
  | .lit _ | .nats _ _ _ => 0
  | .ints _ l r => max (exprRadius l) (exprRadius r)
  | .both l r | .either l r => max (testRadius l) (testRadius r)

def testNodes : Test → Nat
  | .lit _ | .nats _ _ _ => 1
  | .ints _ l r => exprNodes l+exprNodes r+1
  | .both l r | .either l r => testNodes l+testNodes r+1

/-- Both child computations are evaluated and charged, independently of their
    truth values. The control/data copying allowance includes syntax construction. -/
def testBits (a : Nat) : Test → BitWork Bool
  | .lit x => ⟨x,12*a+32⟩
  | .ints op l r =>
      let x := exprBits a l
      let y := exprBits a r
      ⟨intCompare op x.value y.value,x.bitOperations+y.bitOperations+
        school (intWidth x.value) (intWidth y.value)+12*a+32⟩
  | .nats op l r => ⟨natCompare op l r,school (natWidth l) (natWidth r)+
      4*natFieldBits l+4*natFieldBits r+12*a+32⟩
  | .both l r =>
      let x := testBits a l
      let y := testBits a r
      ⟨x.value && y.value,x.bitOperations+y.bitOperations+12*a+32⟩
  | .either l r =>
      let x := testBits a l
      let y := testBits a r
      ⟨x.value || y.value,x.bitOperations+y.bitOperations+12*a+32⟩

theorem test_bits_value (a : Nat) (t : Test) : (testBits a t).value=testValue t := by
  induction t <;> simp only [testBits,testValue,expr_bits_value, *]

theorem test_trace_abs (t : Test) (x : Int) (hx : x∈testInts t) : x.natAbs≤testRadius t := by
  induction t with
  | lit z => simp [testInts] at hx
  | nats op l r => simp [testInts] at hx
  | ints op l r =>
    rcases List.mem_append.mp hx with left | right
    · exact Nat.le_trans (expr_trace_abs l x left) (Nat.le_max_left _ _)
    · exact Nat.le_trans (expr_trace_abs r x right) (Nat.le_max_right _ _)
  | both l r hl hr | either l r hl hr =>
    rcases List.mem_append.mp hx with left | right
    · exact Nat.le_trans (hl left) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hr right) (Nat.le_max_right _ _)

theorem test_trace_width (b : Nat) (t : Test) (radius : testRadius t≤8*(2^b)) :
    ∀x∈testInts t,intWidth x≤b+6 := by
  intro x hx
  have bound := test_trace_abs t x hx
  have power : 2^(b+2)=4*(2^b) := by rw [Nat.pow_add]; simp only [Nat.reducePow]; omega
  have width := small_price_width x (b+2) (by rw [power]; omega)
  omega

theorem test_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (t : Test)
    (ints : ∀x∈testInts t,intWidth x≤w) (nats : ∀x∈testNats t,natWidth x≤w) :
    (testBits a t).bitOperations≤300*testNodes t*w^2 := by
  have sq := square_controls w positive
  induction t with
  | lit z => dsimp only [testBits,testNodes]; omega
  | nats op l r =>
    have lw := nats l (by simp [testNats])
    have rw := nats r (by simp [testNats])
    have work := school_linear_bound _ _ w positive lw rw
    dsimp only [testBits,testNodes,natFieldBits]; omega
  | ints op l r =>
    have lf : ∀x∈exprTrace l,intWidth x≤w := fun x hx => ints x (List.mem_append_left _ hx)
    have rf : ∀x∈exprTrace r,intWidth x≤w := fun x hx => ints x (List.mem_append_right _ hx)
    have lb := expr_bits_bound a w address positive l lf
    have rb := expr_bits_bound a w address positive r rf
    have lw := lf _ (expr_value_in_trace l)
    have rw := rf _ (expr_value_in_trace r)
    have work := school_linear_bound _ _ w positive lw rw
    dsimp only [testBits]
    simp only [expr_bits_value,testNodes,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lb rb ⊢
    omega
  | both l r hl hr | either l r hl hr =>
    have lb := hl (fun x hx => ints x (List.mem_append_left _ hx))
      (fun x hx => nats x (List.mem_append_left _ hx))
    have rb := hr (fun x hx => ints x (List.mem_append_right _ hx))
      (fun x hx => nats x (List.mem_append_right _ hx))
    dsimp only [testBits,testNodes]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at lb rb ⊢
    omega

end EagerBit
end Ohlc
