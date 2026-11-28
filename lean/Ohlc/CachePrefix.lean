import Ohlc.FrontendOperandAudit

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace CacheArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend

/-- The list index describes a stored prefix in erased proofs only. The
    executable fields are an action (pointer, heap, compositional counter). -/
structure PrefixStage {q : Nat} (H : Heap q) (large : 12<2^q)
    (xs : List Int) (tail : Word q) (budget : Nat) where
  result : Action q (Word q)
  next_eq : result.heap.next=H.next+xs.length
  words_eq : result.heap.allocatedWords=H.allocatedWords+5*xs.length
  extended : Extension H result.heap
  represented : ∀zs,PricesRep H large tail zs → PricesRep result.heap large result.value (xs++zs)
  charge : result.bitOperations≤budget*fee q

def emptyPrefix {q : Nat} (H : Heap q) (large : 12<2^q) (tail : Word q) :
    PrefixStage H large [] tail 4 :=
  ⟨⟨tail,H,4*fee q⟩,by simp,by simp,extension_refl H,fun _ rep=>rep,Nat.le_refl _⟩

def prepend {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Int)
    (tail : Word q) (budget : Nat) (old : PrefixStage H large xs tail budget)
    (x : Int) (fits : Fits q (.finite x)) (room : old.result.heap.next+1<2^q) :
    PrefixStage H large (x::xs) tail (budget+31) :=
  let head:=putPrice old.result.heap large x fits old.result.value room
  ⟨⟨head.value,head.heap,old.result.bitOperations+head.bitOperations+4*fee q⟩,
    by rw [put_price_next,old.next_eq]; simp only [List.length_cons]; omega,
    by rw [put_price_words,old.words_eq]; simp only [List.length_cons,Nat.mul_add]; omega,
    by
      change Extension H head.heap
      exact @extension_trans q H old.result.heap head.heap old.extended
        (put_price_extension old.result.heap large x fits old.result.value room),
    by
      intro zs rep
      apply PricesRep.cons
      · exact put_price_rep old.result.heap large x fits old.result.value room
      · exact finite_decode_encode (by omega) x fits
      · exact prices_rep_extension (put_price_extension old.result.heap large x fits old.result.value room)
          large old.result.value (xs++zs) (old.represented zs rep),
    by have a:=old.charge; have h:=put_price_cost old.result.heap large x fits old.result.value room
       dsimp only [head]; simp only [Nat.add_mul] at *; omega⟩

attribute [irreducible] prepend

/-- Fixed-length six-node construction; no executable native profile list. -/
def putSix {q : Nat} (H : Heap q) (large : 12<2^q) (a b c d e f : Int)
    (fits : Fits q (.finite a) ∧ Fits q (.finite b) ∧ Fits q (.finite c) ∧
      Fits q (.finite d) ∧ Fits q (.finite e) ∧ Fits q (.finite f))
    (tail : Word q) (room : H.next+6<2^q) : PrefixStage H large [a,b,c,d,e,f] tail 190 :=
  let s0:=emptyPrefix H large tail
  let s1:=prepend H large [] tail 4 s0 f fits.2.2.2.2.2 (by change H.next+1<2^q; omega)
  let s2:=prepend H large [f] tail 35 s1 e fits.2.2.2.2.1 (by rw [s1.next_eq]; simp only [List.length_cons,List.length_nil]; omega)
  let s3:=prepend H large [e,f] tail 66 s2 d fits.2.2.2.1 (by rw [s2.next_eq]; simp only [List.length_cons,List.length_nil]; omega)
  let s4:=prepend H large [d,e,f] tail 97 s3 c fits.2.2.1 (by rw [s3.next_eq]; simp only [List.length_cons,List.length_nil]; omega)
  let s5:=prepend H large [c,d,e,f] tail 128 s4 b fits.2.1 (by rw [s4.next_eq]; simp only [List.length_cons,List.length_nil]; omega)
  prepend H large [b,c,d,e,f] tail 159 s5 a fits.1 (by rw [s5.next_eq]; simp only [List.length_cons,List.length_nil]; omega)

attribute [irreducible] putSix

def putThree {q : Nat} (H : Heap q) (large : 12<2^q) (a b c : Int)
    (fits : Fits q (.finite a) ∧ Fits q (.finite b) ∧ Fits q (.finite c))
    (tail : Word q) (room : H.next+3<2^q) : PrefixStage H large [a,b,c] tail 97 :=
  let s0:=emptyPrefix H large tail
  let s1:=prepend H large [] tail 4 s0 c fits.2.2 (by change H.next+1<2^q; omega)
  let s2:=prepend H large [c] tail 35 s1 b fits.2.1 (by rw [s1.next_eq]; simp only [List.length_cons,List.length_nil]; omega)
  prepend H large [b,c] tail 66 s2 a fits.1 (by rw [s2.next_eq]; simp only [List.length_cons,List.length_nil]; omega)

attribute [irreducible] putThree

theorem fits_signed_width {q : Nat} (large : 12<2^q) (z : Int) (fits : Fits q (.finite z)) :
    intWidth z≤q+3 := by
  have pos : 1≤q := by cases q with | zero => simp at large | succ n => omega
  have h:=int_width_of_magnitude z q pos fits
  omega

theorem fits_school_fee {q : Nat} (large : 12<2^q) (x y : Int)
    (hx : Fits q (.finite x)) (hy : Fits q (.finite y)) :
    school (intWidth x) (intWidth y)≤fee q :=
  signed_comparison_fee q x y (fits_signed_width large x hx) (fits_signed_width large y hy)

def profileValues (p d : Int) : List Int := [p-1,p,p+1,p+d-1,p+d,p+d+1]
def ProfileFits (q : Nat) (p d : Int) : Prop := ∀x∈profileValues p d,Fits q (.finite x)

def profileBlock {q : Nat} (H : Heap q) (large : 12<2^q) (p d : Int)
    (fits : ProfileFits q p d) (dfit : Fits q (.finite d)) (tail : Word q)
    (room : H.next+6<2^q) : PrefixStage H large (profileValues p d) tail 220 :=
  let minus:=subBits p 1
  let plus:=addBits p 1
  let sum:=addBits p d
  let sumMinus:=subBits sum.value 1
  let sumPlus:=addBits sum.value 1
  let nodes:=putSix H large minus.value p plus.value sumMinus.value sum.value sumPlus.value
    ⟨fits _ (by simp [profileValues,minus,subBits]),fits _ (by simp [profileValues]),
     fits _ (by simp [profileValues,plus,addBits]),fits _ (by simp [profileValues,sumMinus,sum,subBits,addBits]),
     fits _ (by simp [profileValues,sum,addBits]),fits _ (by simp [profileValues,sumPlus,sum,addBits])⟩ tail room
  ⟨⟨nodes.result.value,nodes.result.heap,nodes.result.bitOperations+minus.bitOperations+plus.bitOperations+
      sum.bitOperations+sumMinus.bitOperations+sumPlus.bitOperations+24*fee q⟩,
    nodes.next_eq,nodes.words_eq,nodes.extended,nodes.represented,
    by have a:=nodes.charge
       have pfit:=fits p (by simp [profileValues])
       have sfit:=fits (p+d) (by simp [profileValues])
       have one : Fits q (.finite 1) := by change 1<2^q; omega
       have pm:=fits_school_fee large p 1 pfit one
       have pd:=fits_school_fee large p d pfit dfit
       have sp:=fits_school_fee large (p+d) 1 sfit one
       dsimp only [minus,plus,sum,sumMinus,sumPlus,subBits,addBits] at *
       omega⟩

attribute [irreducible] profileBlock

def entryBlock {q : Nat} (H : Heap q) (large : 12<2^q) (E d : Int)
    (fits : Fits q (.finite E) ∧ Fits q (.finite (E+d-1)) ∧ Fits q (.finite (E+d)))
    (dfit : Fits q (.finite d)) (tail : Word q) (room : H.next+3<2^q) :
    PrefixStage H large [E,E+d-1,E+d] tail 120 :=
  let sum:=addBits E d
  let lower:=subBits sum.value 1
  let nodes:=putThree H large E lower.value sum.value fits tail room
  ⟨⟨nodes.result.value,nodes.result.heap,nodes.result.bitOperations+sum.bitOperations+lower.bitOperations+20*fee q⟩,
    nodes.next_eq,nodes.words_eq,nodes.extended,nodes.represented,
    by have a:=nodes.charge
       have one : Fits q (.finite 1) := by change 1<2^q; omega
       have ed:=fits_school_fee large E d fits.1 dfit
       have pm:=fits_school_fee large (E+d) 1 fits.2.2 one
       dsimp only [sum,lower,addBits,subBits] at *
       omega⟩

attribute [irreducible] entryBlock

end CacheArena
end Ohlc
