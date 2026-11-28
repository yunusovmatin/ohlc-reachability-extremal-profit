import Ohlc.EagerBoolean

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

def noStopTest (P : Params) (c : Candle) : Live → Test
  | .waiting => .either (.ints .lt (.lit c.H) (.lit P.E))
      (.both (.ints .le (.lit P.E) (.lit c.H)) (.ints .lt (.bin .sub (.lit c.H) (.lit P.d)) (.lit c.C)))
  | .active h => .both (.ints .lt (.bin .sub (.lit h) (.lit P.d)) (.lit c.L))
      (.ints .lt (.bin .sub (.bin .high (.lit h) (.lit c.H)) (.lit P.d)) (.lit c.C))

def firstTest (P : Params) (c : Candle) : Live → Int → Test
  | .waiting,f => .both (.ints .le (.bin .high (.lit P.E) (.bin .add (.lit c.L) (.lit P.d))) (.lit f))
      (.ints .le (.lit f) (.lit c.H))
  | .active h,f => .both (.ints .le (.lit h) (.lit f))
      (.both (.ints .le (.bin .add (.lit c.L) (.lit P.d)) (.lit f))
        (.either (.ints .eq (.lit f) (.lit h)) (.ints .le (.lit f) (.lit c.H))))

def finalTest (P : Params) (c : Candle) (z : Bool) (h : Int) : Test :=
  .both (.ints .le (.lit P.E) (.lit c.H))
    (.both (.ints .le (.bin .high (.lit P.E) (.lit c.C)) (.lit h))
      (.both (.ints .le (.lit h) (.bin .low (.lit c.H) (.bin .sub (.bin .add (.lit c.C) (.lit P.d)) (.lit 1))))
        (.either (.lit z) (.ints .eq (.lit h) (.lit c.H)))))

def liveTest (P : Params) (p : Int) : Live → Test
  | .waiting => .ints .lt (.lit p) (.lit P.E)
  | .active h => .both (.ints .le (.bin .high (.lit P.E) (.lit p)) (.lit h))
      (.ints .le (.lit h) (.bin .sub (.bin .add (.lit p) (.lit P.d)) (.lit 1)))

def lossTest (P : Params) (f : Int) : Test :=
  .ints .lt (.lit f) (.bin .add (.lit P.E) (.lit P.d))

theorem no_stop_test_value (P : Params) (c : Candle) (l : Live) :
    testValue (noStopTest P c l)=(noStop P c l).value := by
  cases l <;> rfl

theorem first_test_value (P : Params) (c : Candle) (l : Live) (f : Int) :
    testValue (firstTest P c l f)=(first P c l f).value := by
  cases l <;> rfl

theorem final_test_value (P : Params) (c : Candle) (z : Bool) (h : Int) :
    testValue (finalTest P c z h)=(finalActive P c z h).value := rfl

theorem live_test_value (P : Params) (p : Work Int) (l : Live) :
    testValue (liveTest P p.value l)=(liveValid P p l).value := by cases l <;> rfl

def LiveBound (m : Nat) : Live → Prop
  | .waiting => True
  | .active h => h.natAbs≤m

def CandleBound (m : Nat) (c : Candle) : Prop :=
  c.O.natAbs≤m ∧ c.H.natAbs≤m ∧ c.L.natAbs≤m ∧ c.C.natAbs≤m

def ParamBound (m : Nat) (P : Params) : Prop := P.E.natAbs≤m ∧ P.d.natAbs≤m

theorem local_test_catalogue (m : Nat) (positive : 1≤m) (P : Params) (c : Candle)
    (params : ParamBound m P) (prices : CandleBound m c) (l : Live) (mode : LiveBound m l)
    (f : Int) (peak : f.natAbs≤m) (z : Bool) :
    testRadius (noStopTest P c l)≤8*m ∧ testRadius (firstTest P c l f)≤8*m ∧
    testRadius (finalTest P c z f)≤8*m ∧ testRadius (lossTest P f)≤8*m ∧
    testNodes (noStopTest P c l)≤100 ∧ testNodes (firstTest P c l f)≤100 ∧
    testNodes (finalTest P c z f)≤100 ∧ testNodes (lossTest P f)≤100 ∧
    testNats (noStopTest P c l)=[] ∧ testNats (firstTest P c l f)=[] ∧
    testNats (finalTest P c z f)=[] ∧ testNats (lossTest P f)=[] := by
  rcases params with ⟨pe,pd⟩
  rcases prices with ⟨po,ph,pl,pc⟩
  cases l <;>
    simp only [LiveBound] at mode <;>
    simp only [noStopTest,firstTest,finalTest,lossTest,testRadius,exprRadius,testNodes,exprNodes,
      testNats,Int.natAbs_one,List.nil_append, Nat.max_le, and_true] <;> omega

theorem live_test_catalogue (m : Nat) (positive : 1≤m) (P : Params) (params : ParamBound m P)
    (p : Int) (price : p.natAbs≤m) (l : Live) (mode : LiveBound m l) :
    testRadius (liveTest P p l)≤8*m ∧ testNodes (liveTest P p l)≤100 ∧ testNats (liveTest P p l)=[] := by
  rcases params with ⟨pe,pd⟩
  cases l <;> simp only [LiveBound] at mode <;>
    simp only [liveTest,testRadius,exprRadius,testNodes,exprNodes,testNats,Int.natAbs_one,List.nil_append, Nat.max_le, and_true] <;> omega

theorem bounded_test_bits (I : Instance) (b : Nat) (t : Test) (radius : testRadius t≤8*(2^b))
    (nodes : testNodes t≤100) (noNats : testNats t=[]) :
    (testBits (addressWidth I) t).bitOperations≤30000*(wordBudget I b)^2 := by
  have widths := test_trace_width b t radius
  have bound := test_bits_bound (addressWidth I) (wordBudget I b)
    (by dsimp [addressWidth,wordBudget]; omega) (budget_positive I b) t
    (fun x hx => Nat.le_trans (widths x hx) (by dsimp [wordBudget]; omega))
    (by intro x hx; rw [noNats] at hx; contradiction)
  have scaled := Nat.mul_le_mul_right ((wordBudget I b)^2) (Nat.mul_le_mul_left 300 nodes)
  exact Nat.le_trans bound scaled

end EagerBit
end Ohlc
