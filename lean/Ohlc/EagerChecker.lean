import Ohlc.EagerLookup

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

def boolBits (a : Nat) (x : Bool) : BitWork Bool := ⟨x,12*a+32⟩
def andBits (a : Nat) (x y : BitWork Bool) : BitWork Bool :=
  ⟨x.value && y.value,x.bitOperations+y.bitOperations+12*a+32⟩
def orBits (a : Nat) (x y : BitWork Bool) : BitWork Bool :=
  ⟨x.value || y.value,x.bitOperations+y.bitOperations+12*a+32⟩
def codeRead (a : Nat) (e : Code) : Nat := 4*codeSize e+12*a+32

def retainedBits (I : Instance) (C : Cache I) : Live → BitWork Bool
  | .waiting => boolBits (addressWidth I) true
  | .active h => memberBits (addressWidth I) h C.critical

def validBits (I : Instance) (C : Cache I) (v : Vertex) : BitWork Bool :=
  let a := addressWidth I
  let result : BitWork Bool := match v with
    | .boundary i l =>
        let p := boundaryBits I C i
        let test := testBits a (liveTest I.params p.value l)
        let g := andBits a (testBits a (.nats .le i C.size)) (andBits a (retainedBits I C l) test)
        ⟨g.value,p.bitOperations+g.bitOperations⟩
    | .postLoss i _ => testBits a (.nats .lt i C.size)
    | .terminal _ => boolBits a true
  ⟨result.value,result.bitOperations+4*vertexSize v+12*a+32⟩

def guardBits (I : Instance) (C : Cache I) (e : Code) : BitWork Bool :=
  let a := addressWidth I
  let result : BitWork Bool := match e with
  | .noStop i l =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size))
        (andBits a (retainedBits I C l) (testBits a (noStopTest I.params b.value l)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .firstLoss i l f =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size)) (andBits a (retainedBits I C l)
        (andBits a (memberBits a f C.critical) (andBits a (testBits a (firstTest I.params b.value l f))
          (testBits a (lossTest I.params f)))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .firstDisable i l f =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size)) (andBits a (retainedBits I C l)
        (andBits a (memberBits a f C.critical) (testBits a (firstTest I.params b.value l f))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .repeatLoss i _ f =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size)) (andBits a (memberBits a f C.critical)
        (andBits a (testBits a (firstTest I.params b.value .waiting f)) (testBits a (lossTest I.params f))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .repeatDisable i _ f =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size))
        (andBits a (memberBits a f C.critical) (testBits a (firstTest I.params b.value .waiting f)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .finishWaiting i =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size)) (testBits a (.ints .lt (.lit b.value.C) (.lit I.params.E)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .finishActive i z h =>
      let b := barBits I C i
      let g := andBits a (testBits a (.nats .lt i C.size))
        (andBits a (memberBits a h C.critical) (testBits a (finalTest I.params b.value z h)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .marking l => retainedBits I C l
  | .padding _ => boolBits a false
  ⟨result.value,result.bitOperations+codeRead a e⟩

def originBits (I : Instance) (C : Cache I) (e : Code) : BitWork Vertex :=
  let v := match e with
    | .noStop i l | .firstLoss i l _ | .firstDisable i l _ => Vertex.boundary i l
    | .repeatLoss i z _ | .repeatDisable i z _ | .finishActive i z _ => Vertex.postLoss i z
    | .finishWaiting i => Vertex.postLoss i true
    | .marking l => Vertex.boundary C.size l
    | .padding t => Vertex.terminal t
  ⟨v,codeRead (addressWidth I) e+4*vertexSize v+12*addressWidth I+32⟩

def highTest (c : Candle) : Live → Int → Test
  | .waiting,f => .ints .eq (.lit f) (.lit c.H)
  | .active _,f => .ints .le (.lit c.H) (.lit f)

def exitTest (P : Params) (f : Int) : Test := .ints .le (.bin .add (.lit P.E) (.lit P.d)) (.lit f)

def destBits (I : Instance) (C : Cache I) (e : Code) : BitWork Vertex :=
  let a := addressWidth I
  let result : BitWork Vertex := match e with
  | .noStop i l =>
      let b := barBits I C i
      let mode : BitWork Live := match l with
        | .waiting => let test := testBits a (.ints .lt (.lit b.value.H) (.lit I.params.E))
                      ⟨if test.value then .waiting else .active b.value.H,test.bitOperations+4*liveSize (.active b.value.H)+12*a+32⟩
        | .active h => let peak := exprBits a (.bin .high (.lit h) (.lit b.value.H))
                       ⟨.active peak.value,peak.bitOperations+4*liveSize (.active peak.value)+12*a+32⟩
      let index := indexAddBits i 1
      ⟨.boundary index.value mode.value,b.bitOperations+mode.bitOperations+index.bitOperations⟩
  | .firstLoss i l f =>
      let b := barBits I C i
      let flag := testBits a (highTest b.value l f)
      ⟨.postLoss i flag.value,b.bitOperations+flag.bitOperations⟩
  | .repeatLoss i z f =>
      let b := barBits I C i
      let flag := testBits a (.either (.lit z) (.ints .eq (.lit f) (.lit b.value.H)))
      ⟨.postLoss i flag.value,b.bitOperations+flag.bitOperations⟩
  | .firstDisable _ _ f | .repeatDisable _ _ f =>
      let test := testBits a (exitTest I.params f)
      ⟨.terminal (if test.value then .nonloss else .loss),test.bitOperations⟩
  | .finishWaiting i => let index := indexAddBits i 1; ⟨.boundary index.value .waiting,index.bitOperations⟩
  | .finishActive i _ h => let index := indexAddBits i 1; ⟨.boundary index.value (.active h),index.bitOperations⟩
  | .marking _ => ⟨.terminal .live,12*a+32⟩
  | .padding t => ⟨.terminal t,12*a+32⟩
  ⟨result.value,result.bitOperations+codeRead a e+4*vertexSize result.value+12*a+32⟩

def gainExpr (P : Params) (p : Int) : Code → Expr
  | .firstLoss _ _ f | .firstDisable _ _ f | .repeatLoss _ _ f | .repeatDisable _ _ f =>
      .bin .sub (.bin .sub (.lit f) (.lit P.E)) (.lit P.d)
  | .marking (.active _) => .bin .sub (.lit p) (.lit P.E)
  | _ => .lit 0

def gainBits (I : Instance) (C : Cache I) (e : Code) : BitWork Int :=
  let a := addressWidth I
  let result : BitWork Int := match e with
  | .marking _ =>
      let p := boundaryBits I C C.size
      let gain := exprBits a (gainExpr I.params p.value e)
      ⟨gain.value,p.bitOperations+gain.bitOperations⟩
  | _ => exprBits a (gainExpr I.params 0 e)
  ⟨result.value,result.bitOperations+codeRead a e⟩

def resourceBits (a : Nat) (e : Code) : BitWork Nat :=
  ⟨resource e,codeRead a e+4*natFieldBits (resource e)+12*a+32⟩

def paddingBits (a : Nat) (e : Code) (t : Terminal) : BitWork Bool :=
  ⟨(match e with | .padding u => decide (u=t) | _ => false),codeRead a e+12*a+48⟩

def evaluateBits (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) : BitWork EdgeData :=
  let a := addressWidth I
  let u := originBits I C e
  let v := destBits I C e
  let g := guardBits I C e
  let sourceValid := validBits I C u.value
  let targetValid := validBits I C v.value
  let p := andBits a g (andBits a sourceValid targetValid)
  let allowed := if pad then orBits a p (andBits a (paddingBits a e c.terminal) (boolBits a (mayPad c))) else p
  let w := gainBits I C e
  let r := resourceBits a e
  ⟨⟨allowed.value,u.value,v.value,r.value,w.value⟩,
    allowed.bitOperations+u.bitOperations+v.bitOperations+w.bitOperations+r.bitOperations+
      4*vertexSize u.value+4*vertexSize v.value+4*intFieldBits w.value+4*natFieldBits r.value+24*a+80⟩

theorem retained_bits_value (I : Instance) (C : Cache I) (l : Live) :
    (retainedBits I C l).value=(retained I C l).value := by cases l <;> simp only [retainedBits,retained,boolBits,val,member_bits_value]

theorem valid_bits_value (I : Instance) (C : Cache I) (v : Vertex) :
    (validBits I C v).value=(validVertex I C v).value := by
  cases v <;> simp only [validBits,validVertex,andBits,band,test_bits_value,testValue,natCompare,
    retained_bits_value,boundary_bits_value,live_test_value,nle,nlt,boolBits,val]

theorem guard_bits_value (I : Instance) (C : Cache I) (e : Code) :
    (guardBits I C e).value=(guard I C e).value := by
  cases e <;> simp only [guardBits,Preparation.guard,andBits,band,test_bits_value,testValue,natCompare,
    retained_bits_value,bar_bits_value,member_bits_value,no_stop_test_value,first_test_value,
    final_test_value,lossTest,exprValue,intApply,intCompare,fresh,nlt,ilt,plus,boolBits,val]

theorem origin_bits_value (I : Instance) (C : Cache I) (e : Code) :
    (originBits I C e).value=(origin I C e).value := by cases e <;> rfl

theorem dest_bits_value (I : Instance) (C : Cache I) (e : Code) :
    (destBits I C e).value=(destination I C e).value := by
  cases e with
  | noStop i l => cases l <;> simp only [destBits,destination,bar_bits_value,test_bits_value,
      expr_bits_value,exprValue,intApply,testValue,intCompare,indexAddBits,noStopTarget,decide_eq_true_eq]
  | firstLoss i l f => cases l <;> simp only [destBits,destination,bar_bits_value,test_bits_value,
      highTest,testValue,intCompare,exprValue,firstHigh]
  | repeatLoss i z f => simp only [destBits,destination,bar_bits_value,test_bits_value,testValue,intCompare,exprValue]
  | firstDisable i l f | repeatDisable i z f => simp only [destBits,destination,test_bits_value,exitTest,
      testValue,intCompare,exprValue,intApply,exitTerminal,decide_eq_true_eq]
  | _ => rfl

theorem gain_bits_value (I : Instance) (C : Cache I) (e : Code) :
    (gainBits I C e).value=(gain I C e).value := by
  cases e with
  | marking l => cases l <;> simp only [gainBits,gain,gainExpr,expr_bits_value,exprValue,intApply,
      boundary_bits_value,mark]
  | _ => simp only [gainBits,gain,gainExpr,expr_bits_value,exprValue,intApply,minus,val]

theorem padding_bits_value (a : Nat) (e : Code) (t : Terminal) :
    (paddingBits a e t).value=(paddingTest e t).value := by cases e <;> rfl

theorem evaluate_bits_value (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateBits I C c pad e).value=(evaluateEdge I C c pad e).value := by
  cases pad <;> simp only [evaluateBits,evaluateEdge,guard_bits_value,valid_bits_value,origin_bits_value,
    dest_bits_value,gain_bits_value,andBits,band,orBits,bor,boolBits,val,resourceBits,padding_bits_value,Bool.false_eq_true,Bool.true_eq,if_false,if_true]

theorem evaluate_bits_legal (I : Instance) (C : Cache I) (c : Component) (pad : Bool) (e : Code) :
    (evaluateBits I C c pad e).value.allowed=true ↔ Bridge.Legal I c pad e := by
  rw [evaluate_bits_value]
  exact edge_allowed I C c pad e

end EagerBit
end Ohlc
