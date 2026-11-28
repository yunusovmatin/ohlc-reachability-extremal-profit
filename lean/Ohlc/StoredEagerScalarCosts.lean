import Ohlc.StoredEagerValues
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace StoredEager
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Loop Frontend CacheArena VertexArena CanonicalArena Integration CandidateArena

theorem word_budget_global (I : Instance) (b : Nat) : wordBudget I b≤globalWidth I b ∧ b+6≤globalWidth I b := by
  dsimp only [wordBudget,globalWidth,combinedWidth]; omega

theorem fee_controls (q : Nat) (positive : 1≤q) : q^2≤fee q ∧ q≤fee q ∧ 1≤fee q := by
  have h:=Nat.pow_le_pow_left (show q≤q+3 by omega) 2
  have s:=square_controls q positive
  dsimp only [fee]; omega

theorem bounded_test (I : Instance) (b : Nat) (t : Test) (radius : testRadius t≤8*(2^b))
    (nodes : testNodes t≤100) (noNats : testNats t=[]) :
    (testBits (globalWidth I b) t).bitOperations≤30000*fee (globalWidth I b) := by
  have ints:=test_trace_width b t radius
  have widths:=word_budget_global I b
  have positive:=global_width_positive I b
  have bound:=test_bits_bound (globalWidth I b) (globalWidth I b) (Nat.le_refl _) positive t
    (fun x hx=>Nat.le_trans (ints x hx) widths.2)
    (by intro x hx; rw [noNats] at hx; contradiction)
  have scaled:=Nat.mul_le_mul_right ((globalWidth I b)^2) (Nat.mul_le_mul_left 300 nodes)
  have fees:=Nat.mul_le_mul_left 30000 (fee_controls _ positive).1
  exact Nat.le_trans bound (Nat.le_trans scaled fees)

theorem index_test_bound (I : Instance) (b : Nat) (op : Compare) (i j : Nat)
    (hi : i≤N I+1) (hj : j≤N I+1) :
    (testBits (globalWidth I b) (.nats op i j)).bitOperations≤300*fee (globalWidth I b) := by
  have iw:=Nat.le_trans (bounded_index_width I b i hi) (word_budget_global I b).1
  have jw:=Nat.le_trans (bounded_index_width I b j hj) (word_budget_global I b).1
  have bound:=test_bits_bound (globalWidth I b) (globalWidth I b) (Nat.le_refl _) (global_width_positive I b)
    (.nats op i j) (by intro x hx; contradiction)
    (by intro x hx; simp only [testNats,List.mem_cons,List.not_mem_nil,or_false] at hx
        rcases hx with rfl|rfl <;> assumption)
  have fees:=Nat.mul_le_mul_left 300 (fee_controls _ (global_width_positive I b)).1
  exact Nat.le_trans (by simpa only [testNodes,Nat.mul_one] using bound) fees

theorem local_guard_costs (I : Instance) (b : Nat) (fit : InputFits I b) (c : Candle)
    (hc : CandleBound (2^b) c) (l : Live) (hl : LiveBound (2^b) l)
    (f : Int) (hf : f.natAbs≤2^b) (z : Bool) :
    (testBits (globalWidth I b) (noStopTest I.params c l)).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (firstTest I.params c l f)).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (finalTest I.params c z f)).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (lossTest I.params f)).bitOperations≤30000*fee (globalWidth I b) := by
  rcases local_test_catalogue (2^b) (Nat.one_le_pow _ _ (by decide)) I.params c (params_bound I b fit) hc l hl f hf z with
    ⟨r1,r2,r3,r4,n1,n2,n3,n4,t1,t2,t3,t4⟩
  exact ⟨bounded_test I b _ r1 n1 t1,bounded_test I b _ r2 n2 t2,bounded_test I b _ r3 n3 t3,bounded_test I b _ r4 n4 t4⟩

theorem live_test_cost (I : Instance) (b : Nat) (fit : InputFits I b) (p : Int)
    (hp : p.natAbs≤2^b) (l : Live) (hl : LiveBound (2^b) l) :
    (testBits (globalWidth I b) (liveTest I.params p l)).bitOperations≤30000*fee (globalWidth I b) := by
  obtain ⟨r,n,t⟩:=live_test_catalogue (2^b) (Nat.one_le_pow _ _ (by decide)) I.params (params_bound I b fit) p hp l hl
  exact bounded_test I b _ r n t

theorem comparison_cost (I : Instance) (b : Nat) (op : Compare) (x y : Int)
    (hx : x.natAbs≤2^b) (hy : y.natAbs≤2^b) :
    (testBits (globalWidth I b) (.ints op (.lit x) (.lit y))).bitOperations≤30000*fee (globalWidth I b) := by
  apply bounded_test
  · dsimp only [testRadius,exprRadius]; exact Nat.max_le.mpr ⟨by omega,by omega⟩
  · dsimp only [testNodes,exprNodes]; omega
  · rfl

theorem auxiliary_costs (I : Instance) (b : Nat) (fit : InputFits I b) (c : Candle)
    (hc : CandleBound (2^b) c) (l : Live) (f : Int) (hf : f.natAbs≤2^b) (z : Bool) :
    (testBits (globalWidth I b) (highTest c l f)).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (exitTest I.params f)).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (.ints .lt (.lit c.H) (.lit I.params.E))).bitOperations≤30000*fee (globalWidth I b) ∧
    (testBits (globalWidth I b) (.either (.lit z) (.ints .eq (.lit f) (.lit c.H)))).bitOperations≤30000*fee (globalWidth I b) := by
  rcases auxiliary_catalogue (2^b) (Nat.one_le_pow _ _ (by decide)) I.params (params_bound I b fit) c hc l f hf z with
    ⟨hr,hn,ht,er,en,et,cr,rr⟩
  exact ⟨bounded_test I b _ hr hn ht,bounded_test I b _ er en et,
    bounded_test I b _ cr (by dsimp only [testNodes,exprNodes]; omega) rfl,
    bounded_test I b _ rr (by dsimp only [testNodes,exprNodes]; omega) rfl⟩

theorem maximum_expr_cost (I : Instance) (b : Nat) (h H : Int) (hh : h.natAbs≤2^b) (hH : H.natAbs≤2^b) :
    (exprBits (globalWidth I b) (.bin .high (.lit h) (.lit H))).bitOperations≤600*fee (globalWidth I b) := by
  have width : ∀x∈exprTrace (.bin .high (.lit h) (.lit H)),intWidth x≤globalWidth I b := by
    intro x hx
    have w:=test_trace_width b (.ints .eq (.bin .high (.lit h) (.lit H)) (.lit 0))
      (by dsimp only [testRadius,exprRadius]; simp only [Int.natAbs_zero,Nat.max_le]; omega) x (List.mem_append_left _ hx)
    exact Nat.le_trans w (word_budget_global I b).2
  have bound:=expr_bits_bound (globalWidth I b) (globalWidth I b) (Nat.le_refl _) (global_width_positive I b) _ width
  have fees:=Nat.mul_le_mul_left 600 (fee_controls _ (global_width_positive I b)).1
  exact Nat.le_trans (by simpa only [exprNodes,Nat.reduceAdd,Nat.mul_one] using bound) fees

end StoredEager
end Ohlc
