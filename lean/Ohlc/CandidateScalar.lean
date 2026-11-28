import Ohlc.CandidatePriceRead
set_option autoImplicit false
namespace Ohlc
namespace CandidateArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration

inductive Calc | add | sub | mul

def calcValue : Calc → Nat → Nat → Nat
  | .add,x,y=>x+y | .sub,x,y=>x-y | .mul,x,y=>x*y

def calcBits (q : Nat) (op : Calc) (x y : Nat) : BitWork Nat :=
  ⟨calcValue op x y,school (natWidth x) (natWidth y)+4*fee q⟩

def splitBits (q x y : Nat) : BitWork (Nat × Nat) :=
  ⟨(x/y,x%y),2*school (natWidth x) (natWidth y)+8*fee q⟩

def ltBits (q x y : Nat) : BitWork Bool :=
  ⟨decide (x<y),school (natWidth x) (natWidth y)+4*fee q⟩

def eqBits (q x y : Nat) : BitWork Bool :=
  ⟨decide (x=y),school (natWidth x) (natWidth y)+4*fee q⟩

theorem calc_bits_cost {q : Nat} (large : 12<2^q) (op : Calc) (x y : Nat) (hx : x<2^q) (hy : y<2^q) :
    (calcBits q op x y).bitOperations≤5*fee q := by
  have c:=nat_school_fee large x y hx hy
  dsimp only [calcBits]; omega

theorem split_bits_cost {q : Nat} (large : 12<2^q) (x y : Nat) (hx : x<2^q) (hy : y<2^q) :
    (splitBits q x y).bitOperations≤10*fee q := by
  have c:=nat_school_fee large x y hx hy
  dsimp only [splitBits]; omega

theorem lt_bits_cost {q : Nat} (large : 12<2^q) (x y : Nat) (hx : x<2^q) (hy : y<2^q) :
    (ltBits q x y).bitOperations≤5*fee q := by
  have c:=nat_school_fee large x y hx hy
  dsimp only [ltBits]; omega

theorem eq_bits_cost {q : Nat} (large : 12<2^q) (x y : Nat) (hx : x<2^q) (hy : y<2^q) :
    (eqBits q x y).bitOperations≤5*fee q := by
  have c:=nat_school_fee large x y hx hy
  dsimp only [eqBits]; omega

structure Layout where
  count : Nat
  critical : Nat
  inner : Nat
  source : Nat
  candle : Nat
  block : Nat
  total : Nat
  lives : Nat
  repeatWidth : Nat
  deriving Repr,DecidableEq

def layout (n r : Nat) (c : Component) : Layout :=
  ⟨n,r,innerSize r,sourceSize r,candleSize r,n*candleSize r,totalSize n r c,r+1,6*r⟩

def layoutBits (q n r : Nat) (c : Component) : BitWork Layout :=
  let r1:=calcBits q .add r 1
  let twice:=calcBits q .mul 2 r
  let inner:=calcBits q .add 1 twice.value
  let source:=calcBits q .mul r1.value inner.value
  let six:=calcBits q .mul 6 r
  let subtotal:=calcBits q .add source.value six.value
  let candle:=calcBits q .add subtotal.value 1
  let block:=calcBits q .mul n candle.value
  let marks:=calcBits q .add block.value r1.value
  let total:=calcBits q .add marks.value (if mayPad c then 1 else 0)
  ⟨⟨n,r,inner.value,source.value,candle.value,block.value,total.value,r1.value,six.value⟩,
    r1.bitOperations+twice.bitOperations+inner.bitOperations+source.bitOperations+six.bitOperations+
    subtotal.bitOperations+candle.bitOperations+block.bitOperations+marks.bitOperations+total.bitOperations+40*fee q⟩

theorem layout_bits_value (q n r : Nat) (c : Component) : (layoutBits q n r c).value=layout n r c := rfl

structure Plan where
  kind : Nat
  candle : Nat
  liveSlot : Nat
  peakSlot : Nat
  flag : Bool
  deriving Repr,DecidableEq

def repeatPlan (i f : Nat) : Nat → Plan
  | 0=>⟨3,i,0,f,false⟩ | 1=>⟨3,i,0,f,true⟩
  | 2=>⟨4,i,0,f,false⟩ | 3=>⟨4,i,0,f,true⟩
  | 4=>⟨6,i,0,f,false⟩ | _=>⟨6,i,0,f,true⟩

def plan (a : Layout) (j : Nat) : Plan :=
  if j<a.block then
    let i:=j/a.candle
    let k:=j%a.candle
    if k<a.source then
      let l:=k/a.inner
      let t:=k%a.inner
      if t=0 then ⟨0,i,l,0,false⟩ else
        ⟨if (t-1)%2=0 then 1 else 2,i,l,(t-1)/2,false⟩
    else if k-a.source<a.repeatWidth then repeatPlan i ((k-a.source)/6) ((k-a.source)%6)
    else ⟨5,i,0,0,false⟩
  else if j-a.block<a.lives then ⟨7,0,j-a.block,0,false⟩ else ⟨8,0,0,0,false⟩

def codeFromPlan (p : Plan) (l : Live) (f : Int) (c : Component) : Code :=
  match p.kind with
  | 0=>.noStop p.candle l | 1=>.firstLoss p.candle l f | 2=>.firstDisable p.candle l f
  | 3=>.repeatLoss p.candle p.flag f | 4=>.repeatDisable p.candle p.flag f
  | 5=>.finishWaiting p.candle | 6=>.finishActive p.candle p.flag f
  | 7=>.marking l | _=>.padding c.terminal

def evalPlan (xs : List Int) (p : Plan) (c : Component) : Code :=
  codeFromPlan p (liveAt xs p.liveSlot) ((xs[p.peakSlot]?).getD 0) c

theorem repeat_plan_value (xs : List Int) (i f v : Nat) (c : Component) (bound : v<6) :
    evalPlan xs (repeatPlan i f v) c=six i ((xs[f]?).getD 0) v := by
  have cases : v=0 ∨ v=1 ∨ v=2 ∨ v=3 ∨ v=4 ∨ v=5 := by omega
  rcases cases with eq|eq|eq|eq|eq|eq <;> subst v <;> rfl

theorem plan_ordinal_value (n : Nat) (xs : List Int) (c : Component) (j : Nat) :
    evalPlan xs (plan (layout n xs.length c) j) c=ordinal n xs c j := by
  by_cases cand : j<n*candleSize xs.length
  · by_cases src : j%candleSize xs.length<sourceSize xs.length
    · by_cases zero : (j%candleSize xs.length)%innerSize xs.length=0
      · simp [plan,layout,evalPlan,codeFromPlan,ordinal,candleAt,sourceAt,firstAt,cand,src,zero]
      · by_cases parity : (((j%candleSize xs.length)%innerSize xs.length)-1)%2=0
        · simp [plan,layout,evalPlan,codeFromPlan,ordinal,candleAt,sourceAt,firstAt,cand,src,zero,parity]
        · simp [plan,layout,evalPlan,codeFromPlan,ordinal,candleAt,sourceAt,firstAt,cand,src,zero,parity]
    · by_cases rep : j%candleSize xs.length-sourceSize xs.length<6*xs.length
      · simp only [plan,layout,if_pos cand,if_neg src,if_pos rep]
        rw [repeat_plan_value xs _ _ _ c (Nat.mod_lt _ (by decide))]
        simp [ordinal,candleAt,repeatAt,cand,src,rep]
      · simp [plan,layout,evalPlan,codeFromPlan,ordinal,candleAt,cand,src,rep]
  · by_cases mark : j-n*candleSize xs.length<xs.length+1
    · simp [plan,layout,evalPlan,codeFromPlan,ordinal,cand,mark]
    · simp [plan,layout,evalPlan,codeFromPlan,ordinal,cand,mark]

end CandidateArena
end Ohlc
