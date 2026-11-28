import Ohlc.PreparationRecordEncoding

set_option autoImplicit false
namespace Ohlc
namespace PrepareBit
open Weighted Tropical Total Preparation Arithmetic Bit

def consBits {α : Type} (encoded : α → Nat) (address : Nat) (x : α) (tail : BitWork (List α)) : BitWork (List α) :=
  ⟨x::tail.value,tail.bitOperations+encoded x+4*address+4⟩

def candleSize (c : Candle) : Nat :=
  4+intFieldBits c.O+intFieldBits c.H+intFieldBits c.L+intFieldBits c.C

def observedBits (a : Nat) : List Candle → BitWork (List Int)
  | [] => ⟨[],a+2⟩
  | c::cs =>
    let tail := observedBits a cs
    let result := consBits intFieldBits a c.O (consBits intFieldBits a c.H
      (consBits intFieldBits a c.L (consBits intFieldBits a c.C tail)))
    ⟨result.value,result.bitOperations+candleSize c+4*a+4⟩

theorem observed_bits_value (a : Nat) (cs : List Candle) :
    (observedBits a cs).value=(observedWork cs).value := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [observedBits,observedWork,consBits,ih]

def highBits (a : Nat) (base : Int) : List Candle → BitWork Int
  | [] => ⟨base,intFieldBits base+a+2⟩
  | c::cs =>
    let tail := highBits a base cs
    let cmp := compareBits c.H tail.value
    let result := if cmp.value then tail.value else c.H
    ⟨result,tail.bitOperations+cmp.bitOperations+intFieldBits c.H+intFieldBits result+6*a+6⟩

theorem high_bits_value (a : Nat) (base : Int) (cs : List Candle) :
    (highBits a base cs).value=(highWork base cs).value := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    dsimp only [highBits,highWork,compareBits]
    rw [ih]
    by_cases le : c.H≤(highWork base cs).value <;> simp only [le,decide_true,decide_false,Bool.false_eq_true,if_true,if_false]
    all_goals omega

def profileBits (a : Nat) (p d : Int) (tail : BitWork (List Int)) : BitWork (List Int) :=
  let pm := subBits p 1
  let pp := addBits p 1
  let pd0 := addBits p d
  let pdm := subBits pd0.value 1
  let pd1 := addBits p d
  let pd2 := addBits p d
  let pdp := addBits pd2.value 1
  let result := consBits intFieldBits a pm.value (consBits intFieldBits a p
    (consBits intFieldBits a pp.value (consBits intFieldBits a pdm.value
      (consBits intFieldBits a pd1.value (consBits intFieldBits a pdp.value tail)))))
  ⟨result.value,result.bitOperations+pm.bitOperations+pp.bitOperations+pd0.bitOperations+pdm.bitOperations+
    pd1.bitOperations+pd2.bitOperations+pdp.bitOperations+8*a+10⟩

def profilesBits (a : Nat) (d : Int) : List Int → BitWork (List Int)
  | [] => ⟨[],a+2⟩
  | p::ps => profileBits a p d (profilesBits a d ps)

theorem profiles_bits_value (a : Nat) (d : Int) (ps : List Int) :
    (profilesBits a d ps).value=(profiles d ps).value := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [profilesBits,profileBits,profiles,consBits,addBits,subBits,ih]

def rawBits (a : Nat) (E d : Int) (ps : List Int) : BitWork (List Int) :=
  let tail := profilesBits a d ps
  let sum0 := addBits E d
  let stop := subBits sum0.value 1
  let sum1 := addBits E d
  let result := consBits intFieldBits a E (consBits intFieldBits a stop.value (consBits intFieldBits a sum1.value tail))
  ⟨result.value,result.bitOperations+sum0.bitOperations+stop.bitOperations+sum1.bitOperations+6*a+8⟩

theorem raw_bits_value (a : Nat) (E d : Int) (ps : List Int) :
    (rawBits a E d ps).value=(rawWork E d ps).value := by
  simp only [rawBits,rawWork,consBits,profiles_bits_value,addBits,subBits]

def clippedBits (a : Nat) (E G : Int) : List Int → BitWork (List Int)
  | [] => ⟨[],a+2⟩
  | x::xs =>
    let tail := clippedBits a E G xs
    let lower := compareBits E x
    let upper := compareBits x G
    let result := if lower.value && upper.value then consBits intFieldBits a x tail else tail
    ⟨result.value,result.bitOperations+lower.bitOperations+upper.bitOperations+intFieldBits x+4*a+8⟩

theorem clipped_bits_value (a : Nat) (E G : Int) (xs : List Int) :
    (clippedBits a E G xs).value=(clipped E G xs).value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases lo : E≤x <;> by_cases hi : x≤G <;>
      simp [clippedBits,clipped,compareBits,consBits,lo,hi,ih]

def lengthBits {α : Type} (a : Nat) : List α → BitWork Nat
  | [] => ⟨0,a+2⟩
  | _::xs =>
    let tail := lengthBits a xs
    let next := indexAddBits tail.value 1
    ⟨next.value,tail.bitOperations+next.bitOperations+natFieldBits next.value+6*a+6⟩

theorem length_bits_value {α : Type} (a : Nat) (xs : List α) : (lengthBits a xs).value=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [lengthBits,indexAddBits,ih,List.length_cons]

def addressWidth (I : Instance) : Nat := countLog I+16

def cacheBits (I : Instance) : BitWork (Cache I) :=
  let a := addressWidth I
  let bs := I.bars
  let size := lengthBits a bs
  let prices := observedBits a bs
  let high := highBits a I.first.H I.rest
  let raw := rawBits a I.params.E I.params.d prices.value
  let result := clippedBits a I.params.E high.value raw.value
  ⟨⟨bs,size.value,result.value,rfl,length_bits_value a bs,by
      rw [clipped_bits_value,high_bits_value,raw_bits_value,observed_bits_value]
      exact critical_value I⟩,
    size.bitOperations+prices.bitOperations+high.bitOperations+raw.bitOperations+result.bitOperations+
    intFieldBits I.params.E+intFieldBits I.params.d+natFieldBits I.params.K+10*a+20⟩

theorem cache_bits_value (I : Instance) : (cacheBits I).value=(buildCache I).value := by
  simp only [cacheBits,buildCache,length_bits_value,length_value,clipped_bits_value,raw_bits_value,
    observed_bits_value,high_bits_value,criticalWork]

end PrepareBit
end Ohlc
