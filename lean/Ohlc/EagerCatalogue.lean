import Ohlc.EagerRoot

set_option autoImplicit false
namespace Ohlc
namespace EagerBit
open Weighted Preparation Arithmetic Total Bit PrepareBit

/-- Scalar tests actually evaluated by the eager guard, excluding separately
    bounded natural-index tests and critical-list scans. -/
def guardTests (I : Instance) : Code → List Test
  | .noStop i l => [noStopTest I.params (bar I i) l]
  | .firstLoss i l f => [firstTest I.params (bar I i) l f,lossTest I.params f]
  | .firstDisable i l f => [firstTest I.params (bar I i) l f]
  | .repeatLoss i _ f => [firstTest I.params (bar I i) .waiting f,lossTest I.params f]
  | .repeatDisable i _ f => [firstTest I.params (bar I i) .waiting f]
  | .finishWaiting i => [.ints .lt (.lit (bar I i).C) (.lit I.params.E)]
  | .finishActive i z h => [finalTest I.params (bar I i) z h]
  | .marking _ | .padding _ => []

def destTests (I : Instance) : Code → List Test
  | .noStop i .waiting => [.ints .lt (.lit (bar I i).H) (.lit I.params.E)]
  | .firstLoss i l f => [highTest (bar I i) l f]
  | .repeatLoss i z f => [.either (.lit z) (.ints .eq (.lit f) (.lit (bar I i).H))]
  | .firstDisable _ _ f | .repeatDisable _ _ f => [exitTest I.params f]
  | _ => []

def destExprs (I : Instance) : Code → List Expr
  | .noStop i (.active h) => [.bin .high (.lit h) (.lit (bar I i).H)]
  | _ => []

def vertexTests (I : Instance) : Vertex → List Test
  | .boundary i l => [liveTest I.params (boundaryPrice I i) l]
  | _ => []

theorem guard_tests_radius (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code)
    (fields : CodeFields I e) (t : Test) (ht : t∈guardTests I e) : testRadius t≤8*(2^b) := by
  have pos : 1≤2^b := Nat.one_le_pow _ _ (by decide)
  have pb := params_bound I b fit
  cases e with
  | noStop i l =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) l
      (retained_bound I b fit l fields.2) 0 (by simp) false
    have eq : t=noStopTest I.params (bar I i) l := by simpa only [guardTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]; exact tests.1
  | firstLoss i l f =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) l
      (retained_bound I b fit l fields.2.1) f (critical_magnitude I b fit f fields.2.2) false
    simp only [guardTests,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact tests.2.1
    · exact tests.2.2.2.1
  | firstDisable i l f =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) l
      (retained_bound I b fit l fields.2.1) f (critical_magnitude I b fit f fields.2.2) false
    have eq : t=firstTest I.params (bar I i) l f := by simpa only [guardTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]; exact tests.2.1
  | repeatLoss i z f =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) .waiting
      (by trivial) f (critical_magnitude I b fit f fields.2) z
    simp only [guardTests,List.mem_cons,List.not_mem_nil,or_false] at ht
    rcases ht with rfl | rfl
    · exact tests.2.1
    · exact tests.2.2.2.1
  | repeatDisable i z f =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) .waiting
      (by trivial) f (critical_magnitude I b fit f fields.2) z
    have eq : t=firstTest I.params (bar I i) .waiting f := by simpa only [guardTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]; exact tests.2.1
  | finishWaiting i =>
    have eq : t=.ints .lt (.lit (bar I i).C) (.lit I.params.E) := by simpa only [guardTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    have bc := (bar_bound I b fit i).2.2.2
    have pe := pb.1
    simp only [testRadius,exprRadius,Nat.max_le]; omega
  | finishActive i z h =>
    have tests := local_test_catalogue _ pos I.params _ pb (bar_bound I b fit i) .waiting
      (by trivial) h (critical_magnitude I b fit h fields.2) z
    have eq : t=finalTest I.params (bar I i) z h := by simpa only [guardTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]; exact tests.2.2.1
  | marking l | padding z => simp [guardTests] at ht

theorem dest_tests_radius (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code)
    (fields : CodeFields I e) (t : Test) (ht : t∈destTests I e) : testRadius t≤8*(2^b) := by
  have pos : 1≤2^b := Nat.one_le_pow _ _ (by decide)
  have pb := params_bound I b fit
  cases e with
  | noStop i l =>
    cases l with
    | active h => simp [destTests] at ht
    | waiting =>
      have eq : t=.ints .lt (.lit (bar I i).H) (.lit I.params.E) := by simpa only [destTests,List.mem_cons,List.not_mem_nil,or_false] using ht
      rw [eq]
      exact (auxiliary_catalogue _ pos I.params pb _ (bar_bound I b fit i) .waiting 0 (by simp) false).2.2.2.2.2.2.1
  | firstLoss i l f =>
    have eq : t=highTest (bar I i) l f := by simpa only [destTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    exact (auxiliary_catalogue _ pos I.params pb _ (bar_bound I b fit i) l f (critical_magnitude I b fit f fields.2.2) false).1
  | repeatLoss i z f =>
    have eq : t=.either (.lit z) (.ints .eq (.lit f) (.lit (bar I i).H)) := by simpa only [destTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    exact (auxiliary_catalogue _ pos I.params pb _ (bar_bound I b fit i) .waiting f (critical_magnitude I b fit f fields.2) z).2.2.2.2.2.2.2
  | firstDisable i l f =>
    have eq : t=exitTest I.params f := by simpa only [destTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    exact (auxiliary_catalogue _ pos I.params pb I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) l f
      (critical_magnitude I b fit f fields.2.2) false).2.2.2.1
  | repeatDisable i z f =>
    have eq : t=exitTest I.params f := by simpa only [destTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    exact (auxiliary_catalogue _ pos I.params pb I.first (candle_fields_magnitude I b fit _ List.mem_cons_self) .waiting f
      (critical_magnitude I b fit f fields.2) z).2.2.2.1
  | _ => simp [destTests] at ht

theorem dest_exprs_radius (I : Instance) (b : Nat) (fit : InputFits I b) (e : Code)
    (fields : CodeFields I e) (x : Expr) (hx : x∈destExprs I e) : exprRadius x≤8*(2^b) := by
  cases e with
  | noStop i l =>
    cases l with
    | waiting => simp [destExprs] at hx
    | active h =>
      have eq : x=.bin .high (.lit h) (.lit (bar I i).H) := by simpa only [destExprs,List.mem_cons,List.not_mem_nil,or_false] using hx
      rw [eq]
      have peak := critical_magnitude I b fit h fields.2
      have high := (bar_bound I b fit i).2.1
      dsimp only [exprRadius]; omega
  | _ => simp [destExprs] at hx

theorem vertex_tests_radius (I : Instance) (b : Nat) (fit : InputFits I b) (v : Vertex)
    (hv : VertexBound (N I) (2^b) v) (t : Test) (ht : t∈vertexTests I v) : testRadius t≤8*(2^b) := by
  cases v with
  | boundary i l =>
    have eq : t=liveTest I.params (boundaryPrice I i) l := by simpa only [vertexTests,List.mem_cons,List.not_mem_nil,or_false] using ht
    rw [eq]
    exact (live_test_catalogue _ (Nat.one_le_pow _ _ (by decide)) I.params (params_bound I b fit)
      _ (boundary_magnitude I b fit i) l hv.2).1
  | _ => simp [vertexTests] at ht

/-- Segments of a complete conservative scalar catalogue. Raw copy inputs, all
    recursive expression results, both eager endpoint checks, and extra stop
    prices are included; multiplicity is immaterial to width bounds, not cost. -/
def integerCatalogue (I : Instance) (C : Cache I) (e : Code) : List (List Int) :=
  [observedPrices C.bars,C.critical,codePrices e,[I.params.E,I.params.d,0,1],
    (guardTests I e).flatMap testInts,(destTests I e).flatMap testInts,
    (destExprs I e).flatMap exprTrace,
    exprTrace (gainExpr I.params (boundaryPrice I (N I)) e),
    (vertexTests I (source I e)).flatMap testInts,(vertexTests I (target I e)).flatMap testInts,
    (codePrices e).map (fun h => h-I.params.d)]

theorem integer_catalogue_width (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (e : Code) (fields : CodeFields I e) (segment : List Int) (hs : segment∈integerCatalogue I C e)
    (x : Int) (hx : x∈segment) : intWidth x≤b+6 := by
  simp only [integerCatalogue,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [C.bars_eq] at hx
    have h := fit.2.2 x hx; omega
  · rw [C.critical_eq] at hx
    have h := small_price_width x b (by have h := critical_magnitude I b fit x hx; omega); omega
  · have h := small_price_width x b (by have h := critical_magnitude I b fit x (candidate_prices I e fields x hx); omega); omega
  · have pe := (params_bound I b fit).1
    have pd := (params_bound I b fit).2
    have pos : 1≤2^b := Nat.one_le_pow _ _ (by decide)
    have bound : x.natAbs≤3*(2^b) := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> (try simp only [Int.natAbs_zero,Int.natAbs_one]) <;> omega
    have h := small_price_width x b bound; omega
  · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact test_trace_width b t (guard_tests_radius I b fit e fields t ht) x hx
  · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact test_trace_width b t (dest_tests_radius I b fit e fields t ht) x hx
  · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact radius_width b t (dest_exprs_radius I b fit e fields t ht) x hx
  · exact radius_width b _ (gain_expr_catalogue I b fit e fields _ (boundary_magnitude I b fit (N I))).1 x hx
  · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact test_trace_width b t (vertex_tests_radius I b fit _ (source_bound I b fit e fields) t ht) x hx
  · obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp hx
    exact test_trace_width b t (vertex_tests_radius I b fit _ (target_bound I b fit e fields) t ht) x hx
  · obtain ⟨h,hh,rfl⟩ := List.mem_map.mp hx
    have bound := stop_price_magnitude I b fit h (candidate_prices I e fields h hh)
    have width := small_price_width (h-I.params.d) b (by omega)
    omega

theorem complete_eager_checker (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad : Bool) (e : Code) (mem : e∈(candidatesWork I C c).value) :
    (evaluateBits I C c pad e).value=(evaluateEdge I C c pad e).value ∧
    ((evaluateBits I C c pad e).value.allowed=true ↔ Bridge.Legal I c pad e) ∧
    (evaluateBits I C c pad e).bitOperations≤400000000*(N I+1)*(combinedWidth I b)^2 ∧
    (∀segment∈integerCatalogue I C e,∀x∈segment,intWidth x≤b+6) ∧
    VertexBound (N I) (2^b) (evaluateBits I C c pad e).value.origin ∧
    VertexBound (N I) (2^b) (evaluateBits I C c pad e).value.destination := by
  have fields := measured_candidate_fields I C c e mem
  have root := eager_checker_root I b fit C c pad e mem
  refine ⟨root.1,root.2.1,root.2.2,?_,?_,?_⟩
  · exact fun s hs x hx => integer_catalogue_width I b fit C e fields s hs x hx
  · rw [evaluate_bits_value,(edge_fields I C c pad e).1]
    exact source_bound I b fit e fields
  · rw [evaluate_bits_value,(edge_fields I C c pad e).2.1]
    exact target_bound I b fit e fields

end EagerBit
end Ohlc
