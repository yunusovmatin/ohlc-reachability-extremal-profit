import Ohlc.StoredEagerMembership
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

def retainedBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) : Live → BitWork Bool
  | .waiting => boolBits (q) true
  | .active h => member H large ctx.refs.criticalCount.val ctx.refs.critical h

def validBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (v : Vertex) : BitWork Bool :=
  let a := q
  let result : BitWork Bool := match v with
    | .boundary i l =>
        let p := boundary H large ctx i
        let test := testBits a (liveTest (parameters I ctx rep.1) p.value l)
        let g := andBits a (testBits a (.nats .le i ctx.parameters.count)) (andBits a (retainedBits I H large ctx rep l) test)
        ⟨g.value,p.bitOperations+g.bitOperations⟩
    | .postLoss i _ => testBits a (.nats .lt i ctx.parameters.count)
    | .terminal _ => boolBits a true
  ⟨result.value,result.bitOperations+4*vertexSize v+12*a+32⟩

def guardBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (e : Code) : BitWork Bool :=
  let a := q
  let result : BitWork Bool := match e with
  | .noStop i l =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count))
        (andBits a (retainedBits I H large ctx rep l) (testBits a (noStopTest (parameters I ctx rep.1) b.value l)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .firstLoss i l f =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count)) (andBits a (retainedBits I H large ctx rep l)
        (andBits a (member H large ctx.refs.criticalCount.val ctx.refs.critical f) (andBits a (testBits a (firstTest (parameters I ctx rep.1) b.value l f))
          (testBits a (lossTest (parameters I ctx rep.1) f)))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .firstDisable i l f =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count)) (andBits a (retainedBits I H large ctx rep l)
        (andBits a (member H large ctx.refs.criticalCount.val ctx.refs.critical f) (testBits a (firstTest (parameters I ctx rep.1) b.value l f))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .repeatLoss i _ f =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count)) (andBits a (member H large ctx.refs.criticalCount.val ctx.refs.critical f)
        (andBits a (testBits a (firstTest (parameters I ctx rep.1) b.value .waiting f)) (testBits a (lossTest (parameters I ctx rep.1) f))))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .repeatDisable i _ f =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count))
        (andBits a (member H large ctx.refs.criticalCount.val ctx.refs.critical f) (testBits a (firstTest (parameters I ctx rep.1) b.value .waiting f)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .finishWaiting i =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count)) (testBits a (.ints .lt (.lit b.value.C) (.lit (parameters I ctx rep.1).E)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .finishActive i z h =>
      let b := readCandle I H large ctx rep i
      let g := andBits a (testBits a (.nats .lt i ctx.parameters.count))
        (andBits a (member H large ctx.refs.criticalCount.val ctx.refs.critical h) (testBits a (finalTest (parameters I ctx rep.1) b.value z h)))
      ⟨g.value,b.bitOperations+g.bitOperations⟩
  | .marking l => retainedBits I H large ctx rep l
  | .padding _ => boolBits a false
  ⟨result.value,result.bitOperations+codeRead a e⟩

def originBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (e : Code) : BitWork Vertex :=
  let v := match e with
    | .noStop i l | .firstLoss i l _ | .firstDisable i l _ => Vertex.boundary i l
    | .repeatLoss i z _ | .repeatDisable i z _ | .finishActive i z _ => Vertex.postLoss i z
    | .finishWaiting i => Vertex.postLoss i true
    | .marking l => Vertex.boundary ctx.parameters.count l
    | .padding t => Vertex.terminal t
  ⟨v,codeRead (q) e+4*vertexSize v+12*q+32⟩

def destBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (e : Code) : BitWork Vertex :=
  let a := q
  let result : BitWork Vertex := match e with
  | .noStop i l =>
      let b := readCandle I H large ctx rep i
      let mode : BitWork Live := match l with
        | .waiting => let test := testBits a (.ints .lt (.lit b.value.H) (.lit (parameters I ctx rep.1).E))
                      ⟨if test.value then .waiting else .active b.value.H,test.bitOperations+4*liveSize (.active b.value.H)+12*a+32⟩
        | .active h => let peak := exprBits a (.bin .high (.lit h) (.lit b.value.H))
                       ⟨.active peak.value,peak.bitOperations+4*liveSize (.active peak.value)+12*a+32⟩
      let index := indexAddBits i 1
      ⟨.boundary index.value mode.value,b.bitOperations+mode.bitOperations+index.bitOperations⟩
  | .firstLoss i l f =>
      let b := readCandle I H large ctx rep i
      let flag := testBits a (highTest b.value l f)
      ⟨.postLoss i flag.value,b.bitOperations+flag.bitOperations⟩
  | .repeatLoss i z f =>
      let b := readCandle I H large ctx rep i
      let flag := testBits a (.either (.lit z) (.ints .eq (.lit f) (.lit b.value.H)))
      ⟨.postLoss i flag.value,b.bitOperations+flag.bitOperations⟩
  | .firstDisable _ _ f | .repeatDisable _ _ f =>
      let test := testBits a (exitTest (parameters I ctx rep.1) f)
      ⟨.terminal (if test.value then .nonloss else .loss),test.bitOperations⟩
  | .finishWaiting i => let index := indexAddBits i 1; ⟨.boundary index.value .waiting,index.bitOperations⟩
  | .finishActive i _ h => let index := indexAddBits i 1; ⟨.boundary index.value (.active h),index.bitOperations⟩
  | .marking _ => ⟨.terminal .live,12*a+32⟩
  | .padding t => ⟨.terminal t,12*a+32⟩
  ⟨result.value,result.bitOperations+codeRead a e+4*vertexSize result.value+12*a+32⟩

def gainBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (e : Code) : BitWork Int :=
  let a := q
  let result : BitWork Int := match e with
  | .marking _ =>
      let p := boundary H large ctx ctx.parameters.count
      let gain := exprBits a (gainExpr (parameters I ctx rep.1) p.value e)
      ⟨gain.value,p.bitOperations+gain.bitOperations⟩
  | _ => exprBits a (gainExpr (parameters I ctx rep.1) 0 e)
  ⟨result.value,result.bitOperations+codeRead a e⟩

def resourceBits (a : Nat) (e : Code) : BitWork Nat :=
  ⟨resource e,codeRead a e+4*natFieldBits (resource e)+12*a+32⟩

def paddingBits (a : Nat) (e : Code) (t : Terminal) : BitWork Bool :=
  ⟨(match e with | .padding u => decide (u=t) | _ => false),codeRead a e+12*a+48⟩

def evaluateBits (I : Instance) {q : Nat} (H : Heap q) (large : 12<2^q) (ctx : Context q) (rep : ContextRep I H large ctx) (c : Component) (pad : Bool) (e : Code) : BitWork EdgeData :=
  let a := q
  let u := originBits I H large ctx rep e
  let v := destBits I H large ctx rep e
  let g := guardBits I H large ctx rep e
  let sourceValid := validBits I H large ctx rep u.value
  let targetValid := validBits I H large ctx rep v.value
  let p := andBits a g (andBits a sourceValid targetValid)
  let allowed := if pad then orBits a p (andBits a (paddingBits a e c.terminal) (boolBits a (mayPad c))) else p
  let w := gainBits I H large ctx rep e
  let r := resourceBits a e
  ⟨⟨allowed.value,u.value,v.value,r.value,w.value⟩,
    allowed.bitOperations+u.bitOperations+v.bitOperations+w.bitOperations+r.bitOperations+
      4*vertexSize u.value+4*vertexSize v.value+4*intFieldBits w.value+4*natFieldBits r.value+24*a+80+40*fee q⟩

end StoredEager
end Ohlc
