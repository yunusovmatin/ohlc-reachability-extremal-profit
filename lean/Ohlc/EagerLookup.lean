import Ohlc.EagerInput

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

def memberBits (a : Nat) (x : Int) : List Int → BitWork Bool
  | [] => ⟨false,12*a+32⟩
  | y::ys =>
      let cost := school (intWidth x) (intWidth y)+4*intFieldBits x+4*intFieldBits y+12*a+32
      if x=y then ⟨true,cost⟩ else
        let tail := memberBits a x ys
        ⟨tail.value,tail.bitOperations+cost⟩

theorem member_bits_value (a : Nat) (x : Int) (xs : List Int) :
    (memberBits a x xs).value=(member x xs).value := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases h : x=y <;> simp only [memberBits,member,h,if_true,if_false,ih]

theorem member_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (x : Int)
    (xw : intWidth x≤w) (xs : List Int) (ysw : ∀y∈xs,intWidth y≤w) :
    (memberBits a x xs).bitOperations≤300*(xs.length+1)*w^2 := by
  have square := square_controls w positive
  induction xs with
  | nil => dsimp only [memberBits,List.length_nil]; omega
  | cons y ys ih =>
    have yw := ysw y List.mem_cons_self
    have tail := ih (fun z hz => ysw z (List.mem_cons_of_mem y hz))
    have cmp := school_linear_bound _ _ w positive xw yw
    dsimp only [memberBits]
    split <;> dsimp only [intFieldBits] <;>
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢ <;> omega

def readBarBits (a : Nat) (fallback : Candle) : List Candle → Nat → BitWork Candle
  | [],i => ⟨fallback,4*candleSize fallback+4*natFieldBits i+12*a+32⟩
  | c::_,0 => ⟨c,4*candleSize c+4*natFieldBits 0+12*a+32⟩
  | c::cs,i+1 =>
      let tail := readBarBits a fallback cs i
      ⟨tail.value,tail.bitOperations+school (natWidth (i+1)) (natWidth 1)+
        4*candleSize c+4*natFieldBits i+12*a+32⟩

theorem read_bar_bits_value (a : Nat) (fallback : Candle) (cs : List Candle) (i : Nat) :
    (readBarBits a fallback cs i).value=(readBar fallback cs i).value := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih => cases i <;> simp only [readBarBits,readBar,ih]

theorem read_bar_bits_bound (a w : Nat) (address : a≤w) (positive : 1≤w) (fallback : Candle)
    (fb : CandleWidth w fallback) (cs : List Candle) (cw : ∀c∈cs,CandleWidth w c) (i : Nat)
    (iw : natWidth i≤w) :
    (readBarBits a fallback cs i).bitOperations≤1000*(cs.length+1)*w^2 := by
  have square := square_controls w positive
  have fs := candle_size_bound w fallback fb
  have one : natWidth 1≤w := by rw [natural_one_width]; exact positive
  have zero : natWidth 0≤w := by exact Nat.le_trans (nat_width_mono (by decide : 0≤1)) one
  induction cs generalizing i with
  | nil => dsimp only [readBarBits,natFieldBits,List.length_nil]; omega
  | cons c cs ih =>
    have csb := candle_size_bound w c (cw c List.mem_cons_self)
    cases i with
    | zero =>
      dsimp only [readBarBits,natFieldBits,List.length_cons]
      simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
      omega
    | succ i =>
      have iwidth := Nat.le_trans (nat_width_mono (show i≤i+1 by omega)) iw
      have tail := ih (fun d hd => cw d (List.mem_cons_of_mem c hd)) i iwidth
      have sub := school_linear_bound _ _ w positive iw one
      dsimp only [readBarBits,natFieldBits]
      simp only [List.length_cons,Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at tail ⊢
      omega

def barBits (I : Instance) (C : Cache I) (i : Nat) : BitWork Candle :=
  readBarBits (addressWidth I) I.first C.bars i

def boundaryBits (I : Instance) (C : Cache I) : Nat → BitWork Int
  | 0 => ⟨I.first.O,4*intFieldBits I.first.O+12*addressWidth I+32⟩
  | i+1 =>
      let c := barBits I C i
      ⟨c.value.C,c.bitOperations+4*intFieldBits c.value.C+12*addressWidth I+32⟩

theorem bar_bits_value (I : Instance) (C : Cache I) (i : Nat) :
    (barBits I C i).value=(barAt I C i).value := read_bar_bits_value _ _ _ _

theorem boundary_bits_value (I : Instance) (C : Cache I) (i : Nat) :
    (boundaryBits I C i).value=(boundaryAt I C i).value := by
  cases i <;> simp only [boundaryBits,boundaryAt,bar_bits_value]

theorem bar_bits_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (i : Nat) :
    CandleBound (2^b) (barBits I C i).value := by
  rw [bar_bits_value,bar_at_value]
  exact bar_bound I b fit i

theorem boundary_bits_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (i : Nat) :
    (boundaryBits I C i).value.natAbs≤2^b := by
  rw [boundary_bits_value,boundary_value]
  exact boundary_magnitude I b fit i

theorem bar_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (i : Nat)
    (hi : i≤N I+1) :
    (barBits I C i).bitOperations≤1000*(N I+1)*(wordBudget I b)^2 := by
  have result := read_bar_bits_bound (addressWidth I) (wordBudget I b)
    (by dsimp [addressWidth,wordBudget]; omega) (budget_positive I b) I.first
    (candle_width I b I.first (candle_fields_magnitude I b fit _ List.mem_cons_self)) C.bars
    (by intro c hc; rw [C.bars_eq] at hc; exact candle_width I b c (candle_fields_magnitude I b fit c hc))
    i (bounded_index_width I b i hi)
  simpa only [barBits,C.bars_eq,N] using result

theorem boundary_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I) (i : Nat)
    (hi : i≤N I+1) :
    (boundaryBits I C i).bitOperations≤1200*(N I+1)*(wordBudget I b)^2 := by
  have a : addressWidth I≤wordBudget I b := by dsimp [addressWidth,wordBudget]; omega
  have sq := square_controls (wordBudget I b) (budget_positive I b)
  have pos : 1≤N I+1 := by omega
  cases i with
  | zero =>
    have width := width_from_magnitude I b I.first.O
      (candle_fields_magnitude I b fit _ List.mem_cons_self).1
    dsimp only [boundaryBits,intFieldBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | succ i =>
    have barcost := bar_bits_bound I b fit C i (by omega)
    have width := width_from_magnitude I b _ (bar_bits_catalogue I b fit C i).2.2.2
    dsimp only [boundaryBits,intFieldBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at barcost ⊢
    omega

end EagerBit
end Ohlc
