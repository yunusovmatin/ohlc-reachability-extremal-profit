import Ohlc.PreparationWork

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted

def noStop (P : Params) (b : Candle) : Live → Work Bool
  | .waiting => bor (ilt (val b.H) (val P.E))
      (band (ile (val P.E) (val b.H)) (ilt (minus (val b.H) (val P.d)) (val b.C)))
  | .active h => band (ilt (minus (val h) (val P.d)) (val b.L))
      (ilt (minus (imax (val h) (val b.H)) (val P.d)) (val b.C))
def first (P : Params) (b : Candle) : Live → Int → Work Bool
  | .waiting,f => band (ile (imax (val P.E) (plus (val b.L) (val P.d))) (val f)) (ile (val f) (val b.H))
  | .active h,f => band (ile (val h) (val f))
      (band (ile (plus (val b.L) (val P.d)) (val f)) (bor (ieq (val f) (val h)) (ile (val f) (val b.H))))
def fresh (P : Params) (b : Candle) (f : Int) : Work Bool := first P b .waiting f
def finalActive (P : Params) (b : Candle) (z : Bool) (h : Int) : Work Bool :=
  band (ile (val P.E) (val b.H))
    (band (ile (imax (val P.E) (val b.C)) (val h))
      (band (ile (val h) (imin (val b.H) (minus (plus (val b.C) (val P.d)) (val 1))))
        (bor (val z) (ieq (val h) (val b.H)))))

theorem no_stop_value (P : Params) (b : Candle) (l : Live) : (noStop P b l).value=true ↔ noStopGuard P b l := by
  cases l <;> simp [noStop,noStopGuard,band,bor,ilt,ile,minus,imax,val]
theorem first_value (P : Params) (b : Candle) (l : Live) (f : Int) :
    (first P b l f).value=true ↔ firstDomain P b l f := by
  cases l <;> simp [first,firstDomain,band,bor,ile,ieq,plus,imax,val]
theorem fresh_value (P : Params) (b : Candle) (f : Int) : (fresh P b f).value=true ↔ newDomain P b f := first_value P b .waiting f
theorem no_stop_charge (P : Params) (b : Candle) (l : Live) : (noStop P b l).charge≤10 := by
  cases l <;> dsimp [noStop,bor,band,ilt,ile,minus,imax,val] <;> omega
theorem first_charge (P : Params) (b : Candle) (l : Live) (f : Int) : (first P b l f).charge≤10 := by
  cases l <;> dsimp [first,band,bor,ile,imax,plus,ieq,val] <;> omega
theorem fresh_charge (P : Params) (b : Candle) (f : Int) : (fresh P b f).charge≤10 := first_charge P b .waiting f
theorem final_active_charge (P : Params) (b : Candle) (z : Bool) (h : Int) : (finalActive P b z h).charge≤15 := by
  dsimp [finalActive,band,bor,ile,imax,imin,plus,minus,ieq,val]; omega

def guard (I : Instance) (C : Cache I) : Code → Work Bool
  | .noStop i l =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (retained I C l) (noStop I.params b.value l))
      ⟨g.value,b.charge+g.charge+1⟩
  | .firstLoss i l f =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (retained I C l) (band (member f C.critical)
        (band (first I.params b.value l f) (ilt (val f) (plus (val I.params.E) (val I.params.d))))))
      ⟨g.value,b.charge+g.charge+1⟩
  | .firstDisable i l f =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (retained I C l) (band (member f C.critical) (first I.params b.value l f)))
      ⟨g.value,b.charge+g.charge+1⟩
  | .repeatLoss i _ f =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (member f C.critical)
        (band (fresh I.params b.value f) (ilt (val f) (plus (val I.params.E) (val I.params.d)))))
      ⟨g.value,b.charge+g.charge+1⟩
  | .repeatDisable i _ f =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (member f C.critical) (fresh I.params b.value f))
      ⟨g.value,b.charge+g.charge+1⟩
  | .finishWaiting i =>
      let b := barAt I C i
      let g := band (nlt i C.size) (ilt (val b.value.C) (val I.params.E))
      ⟨g.value,b.charge+g.charge+1⟩
  | .finishActive i z h =>
      let b := barAt I C i
      let g := band (nlt i C.size) (band (member h C.critical) (finalActive I.params b.value z h))
      ⟨g.value,b.charge+g.charge+1⟩
  | .marking l => retained I C l
  | .padding _ => val false

theorem guard_value (I : Instance) (C : Cache I) (e : Code) : (guard I C e).value=true ↔ codeGuard I e := by
  cases e <;> simp [guard,codeGuard,band,bor,nlt,val,retained_value,member_value,bar_at_value,
    no_stop_value,first_value,fresh_value,ilt,plus,finalActive,ile,imax,imin,minus,ieq,C.size_eq,C.critical_eq]

theorem guard_charge (I : Instance) (C : Cache I) (e : Code) :
    (guard I C e).charge≤6*C.critical.length+3*C.bars.length+40 := by
  cases e with
  | noStop i l =>
    have a := bar_at_charge I C i
    have b := retained_charge I C l
    have d := no_stop_charge I.params (barAt I C i).value l
    dsimp only [guard,band,nlt]; omega
  | firstLoss i l f =>
    have a := bar_at_charge I C i
    have b := retained_charge I C l
    have d := first_charge I.params (barAt I C i).value l f
    have m := member_charge f C.critical
    dsimp only [guard,band,nlt,ilt,plus,val]; omega
  | firstDisable i l f =>
    have a := bar_at_charge I C i
    have b := retained_charge I C l
    have d := first_charge I.params (barAt I C i).value l f
    have m := member_charge f C.critical
    dsimp only [guard,band,nlt]; omega
  | repeatLoss i z f =>
    have a := bar_at_charge I C i
    have d := fresh_charge I.params (barAt I C i).value f
    have m := member_charge f C.critical
    dsimp only [guard,band,nlt,ilt,plus,val]; omega
  | repeatDisable i z f =>
    have a := bar_at_charge I C i
    have d := fresh_charge I.params (barAt I C i).value f
    have m := member_charge f C.critical
    dsimp only [guard,band,nlt]; omega
  | finishWaiting i =>
    have a := bar_at_charge I C i
    dsimp only [guard,band,nlt,ilt,val]; omega
  | finishActive i z h =>
    have a := bar_at_charge I C i
    have d := final_active_charge I.params (barAt I C i).value z h
    have m := member_charge h C.critical
    dsimp only [guard,band,nlt]; omega
  | marking l => have h := retained_charge I C l; dsimp only [guard]; omega
  | padding t => exact Nat.zero_le _

def origin (I : Instance) (C : Cache I) (e : Code) : Work Vertex :=
  match e with
  | .marking l => ⟨.boundary C.size l,1⟩
  | _ => ⟨source I e,1⟩

def destination (I : Instance) (C : Cache I) : Code → Work Vertex
  | .noStop i l => let b := barAt I C i; ⟨.boundary (i+1) (noStopTarget I.params b.value l),b.charge+8⟩
  | .firstLoss i l f => let b := barAt I C i; ⟨.postLoss i (firstHigh b.value l f),b.charge+8⟩
  | .repeatLoss i z f => let b := barAt I C i; ⟨.postLoss i (z || decide (f=b.value.H)),b.charge+8⟩
  | .firstDisable _ _ f | .repeatDisable _ _ f => ⟨.terminal (exitTerminal I.params f),8⟩
  | .finishWaiting i => ⟨.boundary (i+1) .waiting,2⟩
  | .finishActive i _ h => ⟨.boundary (i+1) (.active h),2⟩
  | .marking _ => ⟨.terminal .live,1⟩
  | .padding t => ⟨.terminal t,1⟩

def gain (I : Instance) (C : Cache I) : Code → Work Int
  | .marking l => let p := boundaryAt I C C.size; ⟨mark I.params p.value l,p.charge+3⟩
  | .firstLoss _ _ f | .firstDisable _ _ f | .repeatLoss _ _ f | .repeatDisable _ _ f =>
      minus (minus (val f) (val I.params.E)) (val I.params.d)
  | _ => val 0

theorem origin_value (I : Instance) (C : Cache I) (e : Code) : (origin I C e).value=source I e := by
  cases e <;> simp [origin,source,C.size_eq]
theorem origin_charge (I : Instance) (C : Cache I) (e : Code) : (origin I C e).charge=1 := by cases e <;> rfl
theorem destination_value (I : Instance) (C : Cache I) (e : Code) : (destination I C e).value=target I e := by
  cases e <;> simp [destination,target,bar_at_value]
theorem destination_charge (I : Instance) (C : Cache I) (e : Code) :
    (destination I C e).charge≤3*C.bars.length+9 := by
  cases e with
  | noStop i l => have h := bar_at_charge I C i; dsimp only [destination]; omega
  | firstLoss i l f => have h := bar_at_charge I C i; dsimp only [destination]; omega
  | repeatLoss i z f => have h := bar_at_charge I C i; dsimp only [destination]; omega
  | firstDisable i l f => change 8≤_; omega
  | repeatDisable i z f => change 8≤_; omega
  | finishWaiting i => change 2≤_; omega
  | finishActive i z h => change 2≤_; omega
  | marking l => change 1≤_; omega
  | padding t => change 1≤_; omega
theorem gain_value (I : Instance) (C : Cache I) (e : Code) : (gain I C e).value=weight I e := by
  cases e <;> simp [gain,weight,minus,val,boundary_value,C.size_eq]
theorem gain_charge (I : Instance) (C : Cache I) (e : Code) :
    (gain I C e).charge≤3*C.bars.length+5 := by
  cases e <;> dsimp only [gain,minus,val]
  all_goals first | (have h := boundary_charge I C C.size; omega) | omega

def paddingTest (e : Code) (t : Terminal) : Work Bool :=
  match e with
  | .padding u => ⟨decide (u=t),1⟩
  | _ => ⟨false,1⟩
theorem padding_value (e : Code) (t : Terminal) : (paddingTest e t).value=true ↔ e=.padding t := by
  cases e <;> simp [paddingTest]
theorem padding_charge (e : Code) (t : Terminal) : (paddingTest e t).charge=1 := by cases e <;> rfl

structure EdgeData where
  allowed : Bool
  origin : Vertex
  destination : Vertex
  units : Nat
  gain : Int

def evaluateEdge (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) : Work EdgeData :=
  let u := origin I C e
  let v := destination I C e
  let p := band (guard I C e) (band (validVertex I C u.value) (validVertex I C v.value))
  let allowed := if pad then bor p (band (paddingTest e c.terminal) (val (mayPad c))) else p
  let w := gain I C e
  ⟨⟨allowed.value,u.value,v.value,resource e,w.value⟩,allowed.charge+u.charge+v.charge+w.charge+5⟩

theorem edge_fields (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateEdge I C c pad e).value.origin=source I e ∧
    (evaluateEdge I C c pad e).value.destination=target I e ∧
    (evaluateEdge I C c pad e).value.units=resource e ∧
    (evaluateEdge I C c pad e).value.gain=weight I e := by
  simp only [evaluateEdge,origin_value,destination_value,gain_value,and_self]

theorem edge_allowed (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateEdge I C c pad e).value.allowed=true ↔ Bridge.Legal I c pad e := by
  cases pad <;> simp [evaluateEdge,band,bor,val,guard_value,vertex_value,origin_value,destination_value,
    padding_value,Bridge.Legal,PaddedEdge,PhysicalEdge]

theorem edge_charge (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateEdge I C c pad e).charge≤12*C.critical.length+21*C.bars.length+96 := by
  have g := guard_charge I C e
  have u := origin_charge I C e
  have v := destination_charge I C e
  have a := vertex_charge I C (origin I C e).value
  have b := vertex_charge I C (destination I C e).value
  have w := gain_charge I C e
  have p := padding_charge e c.terminal
  cases pad <;> dsimp [evaluateEdge,band,bor,val] <;> omega

end Preparation
end Ohlc
