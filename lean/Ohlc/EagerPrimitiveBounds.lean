import Ohlc.EagerChecker

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

theorem word_facts (I : Instance) (b : Nat) :
    addressWidth I≤wordBudget I b ∧ 1≤wordBudget I b ∧ b+6≤wordBudget I b := by
  dsimp only [addressWidth,wordBudget]; omega

theorem critical_scan_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (x : Int) (hx : x.natAbs≤2^b) :
    (memberBits (addressWidth I) x C.critical).bitOperations≤7200*(N I+1)*(wordBudget I b)^2 := by
  have bound := member_bits_bound (addressWidth I) (wordBudget I b) (word_facts I b).1
    (word_facts I b).2.1 x (width_from_magnitude I b x hx) C.critical
    (by intro y hy; rw [C.critical_eq] at hy; exact critical_field_width I b fit y hy)
  have scaled := Nat.mul_le_mul_right ((wordBudget I b)^2) (Nat.mul_le_mul_left 300 (critical_linear I C))
  exact Nat.le_trans bound (by simp only [Nat.mul_assoc] at scaled ⊢; omega)

theorem retained_bits_bound (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (l : Live) (hl : LiveBound (2^b) l) :
    (retainedBits I C l).bitOperations≤8000*(N I+1)*(wordBudget I b)^2 := by
  have address := (word_facts I b).1
  have sq := square_controls _ (word_facts I b).2.1
  cases l with
  | waiting =>
    dsimp only [retainedBits,boolBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
    omega
  | active h =>
    have result := critical_scan_bound I b fit C h hl
    dsimp only [retainedBits]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at result ⊢
    omega

theorem index_test_bound (I : Instance) (b : Nat) (op : Compare) (i j : Nat)
    (hi : i≤N I+1) (hj : j≤N I+1) :
    (testBits (addressWidth I) (.nats op i j)).bitOperations≤300*(wordBudget I b)^2 := by
  have iw := bounded_index_width I b i hi
  have jw := bounded_index_width I b j hj
  have bound := test_bits_bound (addressWidth I) (wordBudget I b) (word_facts I b).1
    (word_facts I b).2.1 (.nats op i j) (by intro x hx; contradiction)
    (by intro x hx; simp only [testNats,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl | rfl <;> assumption)
  simpa only [testNodes,Nat.mul_one] using bound

theorem local_guard_costs (I : Instance) (b : Nat) (fit : InputFits I b) (c : Candle)
    (hc : CandleBound (2^b) c) (l : Live) (hl : LiveBound (2^b) l)
    (f : Int) (hf : f.natAbs≤2^b) (z : Bool) :
    (testBits (addressWidth I) (noStopTest I.params c l)).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (firstTest I.params c l f)).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (finalTest I.params c z f)).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (lossTest I.params f)).bitOperations≤30000*(wordBudget I b)^2 := by
  have pos : 1≤2^b := Nat.one_le_pow _ _ (by decide)
  rcases local_test_catalogue (2^b) pos I.params c (params_bound I b fit) hc l hl f hf z with
    ⟨r1,r2,r3,r4,n1,n2,n3,n4,t1,t2,t3,t4⟩
  exact ⟨bounded_test_bits I b _ r1 n1 t1,bounded_test_bits I b _ r2 n2 t2,
    bounded_test_bits I b _ r3 n3 t3,bounded_test_bits I b _ r4 n4 t4⟩

theorem live_guard_cost (I : Instance) (b : Nat) (fit : InputFits I b) (p : Int)
    (hp : p.natAbs≤2^b) (l : Live) (hl : LiveBound (2^b) l) :
    (testBits (addressWidth I) (liveTest I.params p l)).bitOperations≤30000*(wordBudget I b)^2 := by
  obtain ⟨r,n,t⟩ := live_test_catalogue (2^b) (Nat.one_le_pow _ _ (by decide)) I.params (params_bound I b fit) p hp l hl
  exact bounded_test_bits I b _ r n t

theorem auxiliary_catalogue (m : Nat) (pos : 1≤m) (P : Params) (params : ParamBound m P)
    (c : Candle) (hc : CandleBound m c) (l : Live) (f : Int) (hf : f.natAbs≤m) (z : Bool) :
    testRadius (highTest c l f)≤8*m ∧ testNodes (highTest c l f)≤100 ∧ testNats (highTest c l f)=[] ∧
    testRadius (exitTest P f)≤8*m ∧ testNodes (exitTest P f)≤100 ∧ testNats (exitTest P f)=[] ∧
    testRadius (.ints .lt (.lit c.H) (.lit P.E))≤8*m ∧
    testRadius (.either (.lit z) (.ints .eq (.lit f) (.lit c.H)))≤8*m := by
  rcases params with ⟨pe,pd⟩
  rcases hc with ⟨po,ph,pl,pc⟩
  cases l <;> simp only [highTest,exitTest,testRadius,exprRadius,testNodes,exprNodes,testNats,
    List.nil_append,Nat.max_le,and_true,true_and] <;> omega

theorem direct_comparison_cost (I : Instance) (b : Nat) (op : Compare) (x y : Int)
    (hx : x.natAbs≤2^b) (hy : y.natAbs≤2^b) :
    (testBits (addressWidth I) (.ints op (.lit x) (.lit y))).bitOperations≤30000*(wordBudget I b)^2 := by
  apply bounded_test_bits
  · dsimp only [testRadius,exprRadius]; exact Nat.max_le.mpr ⟨by omega,by omega⟩
  · dsimp only [testNodes,exprNodes]; omega
  · rfl

theorem auxiliary_costs (I : Instance) (b : Nat) (fit : InputFits I b) (c : Candle)
    (hc : CandleBound (2^b) c) (l : Live) (f : Int) (hf : f.natAbs≤2^b) (z : Bool) :
    (testBits (addressWidth I) (highTest c l f)).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (exitTest I.params f)).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (.ints .lt (.lit c.H) (.lit I.params.E))).bitOperations≤30000*(wordBudget I b)^2 ∧
    (testBits (addressWidth I) (.either (.lit z) (.ints .eq (.lit f) (.lit c.H)))).bitOperations≤30000*(wordBudget I b)^2 := by
  rcases auxiliary_catalogue (2^b) (Nat.one_le_pow _ _ (by decide)) I.params (params_bound I b fit) c hc l f hf z with
    ⟨hr,hn,ht,er,en,et,cr,rr⟩
  exact ⟨bounded_test_bits I b _ hr hn ht,bounded_test_bits I b _ er en et,
    bounded_test_bits I b _ cr (by dsimp only [testNodes,exprNodes]; omega) rfl,bounded_test_bits I b _ rr (by dsimp only [testNodes,exprNodes]; omega) rfl⟩

theorem maximum_expr_cost (I : Instance) (b : Nat) (h H : Int) (hh : h.natAbs≤2^b) (hH : H.natAbs≤2^b) :
    (exprBits (addressWidth I) (.bin .high (.lit h) (.lit H))).bitOperations≤600*(wordBudget I b)^2 := by
  have bound := expr_bits_bound (addressWidth I) (wordBudget I b) (word_facts I b).1 (word_facts I b).2.1
    (.bin .high (.lit h) (.lit H))
    (fun x hx => Nat.le_trans (radius_width b _ (by dsimp only [exprRadius]; omega) x hx) (word_facts I b).2.2)
  exact bound

theorem gain_expr_catalogue (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (he : CodeFields I e)
    (p : Int) (hp : p.natAbs≤2^b) :
    exprRadius (gainExpr I.params p e)≤8*(2^b) ∧ exprNodes (gainExpr I.params p e)≤5 := by
  have pe := (params_bound I b fit).1
  have pd := (params_bound I b fit).2
  cases e with
  | firstLoss i l f | firstDisable i l f =>
    have pf := critical_magnitude I b fit f he.2.2
    dsimp only [gainExpr,exprRadius,exprNodes]; omega
  | repeatLoss i z f | repeatDisable i z f =>
    have pf := critical_magnitude I b fit f he.2
    dsimp only [gainExpr,exprRadius,exprNodes]; omega
  | marking l => cases l <;> dsimp only [gainExpr,exprRadius,exprNodes] <;> omega
  | _ => dsimp only [gainExpr,exprRadius,exprNodes]; simp only [Int.natAbs_zero]; omega

theorem gain_expr_cost (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code) (he : CodeFields I e)
    (p : Int) (hp : p.natAbs≤2^b) :
    (exprBits (addressWidth I) (gainExpr I.params p e)).bitOperations≤1000*(wordBudget I b)^2 := by
  have catalogue := gain_expr_catalogue I b fit e he p hp
  have bound := expr_bits_bound (addressWidth I) (wordBudget I b) (word_facts I b).1 (word_facts I b).2.1
    (gainExpr I.params p e) (fun x hx => Nat.le_trans (radius_width b _ catalogue.1 x hx) (word_facts I b).2.2)
  have scaled := Nat.mul_le_mul_right ((wordBudget I b)^2) (Nat.mul_le_mul_left 200 catalogue.2)
  exact Nat.le_trans bound scaled

end EagerBit
end Ohlc
