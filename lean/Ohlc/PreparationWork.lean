import Ohlc.ScatterCost

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted Tropical

/-- Algorithm-level unit charges; counter arithmetic is ghost accounting, not bit time. -/
structure Work (α : Type) where
  value : α
  charge : Nat

def val {α : Type} (x : α) : Work α := ⟨x,0⟩
def band (a b : Work Bool) : Work Bool := ⟨a.value && b.value,a.charge+b.charge+1⟩
def bor (a b : Work Bool) : Work Bool := ⟨a.value || b.value,a.charge+b.charge+1⟩
def plus (a b : Work Int) : Work Int := ⟨a.value+b.value,a.charge+b.charge+1⟩
def minus (a b : Work Int) : Work Int := ⟨a.value-b.value,a.charge+b.charge+1⟩
def imax (a b : Work Int) : Work Int := ⟨max a.value b.value,a.charge+b.charge+1⟩
def imin (a b : Work Int) : Work Int := ⟨min a.value b.value,a.charge+b.charge+1⟩
def ile (a b : Work Int) : Work Bool := ⟨decide (a.value≤b.value),a.charge+b.charge+1⟩
def ilt (a b : Work Int) : Work Bool := ⟨decide (a.value<b.value),a.charge+b.charge+1⟩
def ieq (a b : Work Int) : Work Bool := ⟨decide (a.value=b.value),a.charge+b.charge+1⟩
def nle (a b : Nat) : Work Bool := ⟨decide (a≤b),1⟩
def nlt (a b : Nat) : Work Bool := ⟨decide (a<b),1⟩

def member (x : Int) : List Int → Work Bool
  | [] => ⟨false,1⟩
  | y::ys => if x=y then ⟨true,3⟩ else
      let tail := member x ys
      ⟨tail.value,tail.charge+3⟩

theorem member_value (x : Int) (xs : List Int) : (member x xs).value=true ↔ x∈xs := by
  induction xs with
  | nil => simp [member]
  | cons y ys ih => by_cases eq : x=y <;> simp [member,eq,ih,List.mem_cons]

theorem member_charge (x : Int) (xs : List Int) : (member x xs).charge≤3*xs.length+1 := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons y ys ih => simp only [member,List.length_cons]; split <;> dsimp only <;> omega

def readBar (fallback : Candle) : List Candle → Nat → Work Candle
  | [],_ => ⟨fallback,1⟩
  | b::_,0 => ⟨b,2⟩
  | _::bs,i+1 => let tail := readBar fallback bs i; ⟨tail.value,tail.charge+3⟩

theorem read_bar_value (fallback : Candle) (bs : List Candle) (i : Nat) :
    (readBar fallback bs i).value=(bs[i]?).getD fallback := by
  induction bs generalizing i with
  | nil => simp [readBar]
  | cons b bs ih => cases i <;> simp [readBar,ih]

theorem read_bar_charge (fallback : Candle) (bs : List Candle) (i : Nat) :
    (readBar fallback bs i).charge≤3*bs.length+1 := by
  induction bs generalizing i with
  | nil => exact Nat.le_refl 1
  | cons b bs ih =>
    cases i with
    | zero => change 2≤3*(bs.length+1)+1; omega
    | succ i => have h := ih i; change (readBar fallback bs i).charge+3≤3*(bs.length+1)+1; omega

structure Cache (I : Instance) where
  bars : List Candle
  size : Nat
  critical : List Int
  bars_eq : bars=I.bars
  size_eq : size=N I
  critical_eq : critical=I.critical

/-- These computations are actually stored; their construction charge is a separate obligation. -/
def cache (I : Instance) : Cache I :=
  let bs := I.bars
  let n := bs.length
  let critical := I.critical
  ⟨bs,n,critical,rfl,rfl,rfl⟩

def barAt (I : Instance) (C : Cache I) (i : Nat) : Work Candle := readBar I.first C.bars i
def boundaryAt (I : Instance) (C : Cache I) : Nat → Work Int
  | 0 => ⟨I.first.O,1⟩
  | i+1 => let b := barAt I C i; ⟨b.value.C,b.charge+1⟩

theorem bar_at_value (I : Instance) (C : Cache I) (i : Nat) : (barAt I C i).value=bar I i := by
  simp only [barAt,read_bar_value,C.bars_eq,bar]
theorem bar_at_charge (I : Instance) (C : Cache I) (i : Nat) :
    (barAt I C i).charge≤3*C.bars.length+1 := read_bar_charge _ _ _
theorem boundary_value (I : Instance) (C : Cache I) (i : Nat) :
    (boundaryAt I C i).value=boundaryPrice I i := by cases i <;> simp [boundaryAt,boundaryPrice,bar_at_value]
theorem boundary_charge (I : Instance) (C : Cache I) (i : Nat) :
    (boundaryAt I C i).charge≤3*C.bars.length+2 := by
  cases i with
  | zero => change 1≤3*C.bars.length+2; omega
  | succ i => have h := bar_at_charge I C i; change (barAt I C i).charge+1≤_; omega

def retained (I : Instance) (C : Cache I) : Live → Work Bool
  | .waiting => val true
  | .active h => member h C.critical

theorem retained_value (I : Instance) (C : Cache I) (l : Live) :
    (retained I C l).value=true ↔ liveRetained I l := by
  cases l <;> simp [retained,val,member_value,C.critical_eq,liveRetained]
theorem retained_charge (I : Instance) (C : Cache I) (l : Live) :
    (retained I C l).charge≤3*C.critical.length+1 := by cases l <;> simp only [retained,val]; exact Nat.zero_le _; exact member_charge _ _

def liveValid (P : Params) (p : Work Int) : Live → Work Bool
  | .waiting => ilt p (val P.E)
  | .active h => band (ile (imax (val P.E) p) (val h))
      (ile (val h) (minus (plus p (val P.d)) (val 1)))

theorem live_valid_value (P : Params) (p : Work Int) (l : Live) :
    (liveValid P p l).value=true ↔ l.valid P p.value := by
  cases l <;> simp [liveValid,Live.valid,band,ile,ilt,imax,minus,plus,val]
theorem live_valid_charge (P : Params) (p : Work Int) (l : Live) :
    (liveValid P p l).charge≤2*p.charge+6 := by cases l <;> dsimp [liveValid,band,ile,ilt,imax,minus,plus,val] <;> omega

def validVertex (I : Instance) (C : Cache I) : Vertex → Work Bool
  | .boundary i l => band (nle i C.size) (band (retained I C l) (liveValid I.params (boundaryAt I C i) l))
  | .postLoss i _ => nlt i C.size
  | .terminal _ => val true

theorem vertex_value (I : Instance) (C : Cache I) (v : Vertex) :
    (validVertex I C v).value=true ↔ vertexValid I v := by
  cases v <;> simp [validVertex,vertexValid,band,nle,nlt,val,retained_value,live_valid_value,boundary_value,C.size_eq]

theorem vertex_charge (I : Instance) (C : Cache I) (v : Vertex) :
    (validVertex I C v).charge≤3*C.critical.length+6*C.bars.length+14 := by
  cases v with
  | boundary i l =>
    have a := retained_charge I C l
    have b := live_valid_charge I.params (boundaryAt I C i) l
    have d := boundary_charge I C i
    dsimp only [validVertex,band,nle]
    omega
  | postLoss i z => change 1≤_; omega
  | terminal t => exact Nat.zero_le _

end Preparation
end Ohlc
