import Ohlc.Lemma91

set_option autoImplicit false

namespace Ohlc
namespace Weighted

inductive Live where
  | waiting
  | active (peak : Int)
  deriving DecidableEq, Repr

inductive Terminal where
  | live
  | nonloss
  | loss
  deriving DecidableEq, Repr

inductive Vertex where
  | boundary (index : Nat) (mode : Live)
  | postLoss (index : Nat) (high : Bool)
  | terminal (kind : Terminal)
  deriving DecidableEq, Repr

def bar (I : Instance) (i : Nat) : Candle := (I.bars[i]?).getD I.first
def N (I : Instance) : Nat := I.bars.length

def boundaryPrice (I : Instance) : Nat → Int
  | 0 => I.first.O
  | i+1 => (bar I i).C

def GaplessFrom : Int → List Candle → Prop
  | _,[] => True
  | p,b::bs => b.O=p ∧ GaplessFrom b.C bs

def Live.control (l : Live) (completed : Nat) : Control :=
  match l with
  | .waiting => .waiting completed
  | .active h => .active (completed+1) h

def Live.valid (P : Params) (p : Int) : Live → Prop
  | .waiting => p<P.E
  | .active h => max P.E p ≤ h ∧ h ≤ p+P.d-1

def liveRetained (I : Instance) : Live → Prop
  | .waiting => True
  | .active h => h ∈ I.critical

def vertexValid (I : Instance) : Vertex → Prop
  | .boundary i l => i ≤ N I ∧ liveRetained I l ∧ l.valid I.params (boundaryPrice I i)
  | .postLoss i _ => i < N I
  | .terminal _ => True

def noStopTarget (P : Params) (b : Candle) : Live → Live
  | .waiting => if b.H<P.E then .waiting else .active b.H
  | .active h => .active (max h b.H)

def noStopGuard (P : Params) (b : Candle) : Live → Prop
  | .waiting => b.H<P.E ∨ (P.E≤b.H ∧ b.H-P.d<b.C)
  | .active h => h-P.d<b.L ∧ max h b.H-P.d<b.C

def firstDomain (P : Params) (b : Candle) : Live → Int → Prop
  | .waiting,f => max P.E (b.L+P.d)≤f ∧ f≤b.H
  | .active h,f => h≤f ∧ b.L+P.d≤f ∧ (f=h ∨ f≤b.H)

def newDomain (P : Params) (b : Candle) (f : Int) : Prop :=
  max P.E (b.L+P.d)≤f ∧ f≤b.H

def firstHigh (b : Candle) : Live → Int → Bool
  | .waiting,f => decide (f=b.H)
  | .active _,f => decide (b.H≤f)

def exitTerminal (P : Params) (f : Int) : Terminal :=
  if P.E+P.d≤f then .nonloss else .loss

def mark (P : Params) (C : Int) : Live → Int
  | .waiting => 0
  | .active _ => C-P.E

/-- Tags retain edge choices even when source, target and weight coincide. -/
inductive Code where
  | noStop (i : Nat) (l : Live)
  | firstLoss (i : Nat) (l : Live) (f : Int)
  | firstDisable (i : Nat) (l : Live) (f : Int)
  | repeatLoss (i : Nat) (z : Bool) (f : Int)
  | repeatDisable (i : Nat) (z : Bool) (f : Int)
  | finishWaiting (i : Nat)
  | finishActive (i : Nat) (z : Bool) (h : Int)
  | marking (l : Live)
  | padding (t : Terminal)
  deriving DecidableEq, Repr

def source (I : Instance) : Code → Vertex
  | .noStop i l | .firstLoss i l _ | .firstDisable i l _ => .boundary i l
  | .repeatLoss i z _ | .repeatDisable i z _ | .finishActive i z _ => .postLoss i z
  | .finishWaiting i => .postLoss i true
  | .marking l => .boundary (N I) l
  | .padding t => .terminal t

def target (I : Instance) : Code → Vertex
  | .noStop i l => .boundary (i+1) (noStopTarget I.params (bar I i) l)
  | .firstLoss i l f => .postLoss i (firstHigh (bar I i) l f)
  | .firstDisable _ _ f | .repeatDisable _ _ f => .terminal (exitTerminal I.params f)
  | .repeatLoss i z f => .postLoss i (z || decide (f=(bar I i).H))
  | .finishWaiting i => .boundary (i+1) .waiting
  | .finishActive i _ h => .boundary (i+1) (.active h)
  | .marking _ => .terminal .live
  | .padding t => .terminal t

def resource : Code → Nat
  | .noStop _ _ | .finishWaiting _ | .finishActive _ _ _ | .marking _ => 0
  | _ => 1

def weight (I : Instance) : Code → Int
  | .firstLoss _ _ f | .firstDisable _ _ f |
    .repeatLoss _ _ f | .repeatDisable _ _ f => f-I.params.E-I.params.d
  | .marking l => mark I.params (boundaryPrice I (N I)) l
  | _ => 0

def codeGuard (I : Instance) : Code → Prop
  | .noStop i l => i<N I ∧ liveRetained I l ∧ noStopGuard I.params (bar I i) l
  | .firstLoss i l f =>
      i<N I ∧ liveRetained I l ∧ f∈I.critical ∧
        firstDomain I.params (bar I i) l f ∧ f<I.params.E+I.params.d
  | .firstDisable i l f =>
      i<N I ∧ liveRetained I l ∧ f∈I.critical ∧ firstDomain I.params (bar I i) l f
  | .repeatLoss i _ f =>
      i<N I ∧ f∈I.critical ∧ newDomain I.params (bar I i) f ∧ f<I.params.E+I.params.d
  | .repeatDisable i _ f =>
      i<N I ∧ f∈I.critical ∧ newDomain I.params (bar I i) f
  | .finishWaiting i => i<N I ∧ (bar I i).C<I.params.E
  | .finishActive i z h =>
      i<N I ∧ h∈I.critical ∧ I.params.E≤(bar I i).H ∧
        max I.params.E (bar I i).C≤h ∧ h≤min (bar I i).H ((bar I i).C+I.params.d-1) ∧
        (z=true ∨ h=(bar I i).H)
  | .marking l => liveRetained I l
  | .padding _ => False

def PhysicalEdge (I : Instance) (e : Code) : Prop :=
  codeGuard I e ∧ vertexValid I (source I e) ∧ vertexValid I (target I e)

inductive Component where
  | markedLive
  | markedNonloss
  | markedLoss
  | quotaNonloss
  | quotaLoss
  deriving DecidableEq, Repr

def Component.terminal : Component → Terminal
  | .markedLive => .live
  | .markedNonloss | .quotaNonloss => .nonloss
  | .markedLoss | .quotaLoss => .loss

def accepts (P : Params) : Component → Nat → Prop
  | .markedLive,c => c≤P.K-1
  | .markedNonloss,c => c≤P.K
  | .markedLoss,c | .quotaNonloss,c | .quotaLoss,c => c=P.K

def mayPad : Component → Bool
  | .markedLive | .markedNonloss => true
  | _ => false

def budget (P : Params) : Component → Nat
  | .markedLive => P.K-1
  | _ => P.K

def PaddedEdge (I : Instance) (component : Component) (e : Code) : Prop :=
  PhysicalEdge I e ∨
    (e=.padding component.terminal ∧ mayPad component=true)

/-- Walks retain the actual code list, not only endpoints and total weight. -/
inductive Walk (I : Instance) (legal : Code → Prop) :
    Vertex → List Code → Vertex → Nat → Int → Prop where
  | nil (v : Vertex) : Walk I legal v [] v 0 0
  | cons {e es v c w} (edge : legal e)
      (tail : Walk I legal (target I e) es v c w) :
      Walk I legal (source I e) (e::es) v (resource e+c) (weight I e+w)

abbrev PhysicalWalk (I : Instance) := Walk I (PhysicalEdge I)
abbrev PaddedWalk (I : Instance) (c : Component) := Walk I (PaddedEdge I c)

def sourceVertex : Vertex := .boundary 0 .waiting

def Accepted (I : Instance) (component : Component) (es : List Code) (c : Nat) (w : Int) : Prop :=
  PhysicalWalk I sourceVertex es (.terminal component.terminal) c w ∧ accepts I.params component c

end Weighted
end Ohlc
