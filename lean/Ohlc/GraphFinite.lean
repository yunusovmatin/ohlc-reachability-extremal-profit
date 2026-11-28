import Ohlc.GraphStructure

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def liveOptions (I : Instance) : List Live := .waiting :: I.critical.map Live.active

theorem live_options_iff (I : Instance) (l : Live) :
    l∈liveOptions I ↔ liveRetained I l := by
  cases l <;> simp [liveOptions,liveRetained]

def vertexCandidates (I : Instance) : List Vertex :=
  (List.range (N I+1)).flatMap (fun i => (liveOptions I).map (.boundary i)) ++
  ((List.range (N I)).flatMap (fun i => [.postLoss i false,.postLoss i true]) ++
    [.terminal .live,.terminal .nonloss,.terminal .loss])

def sourceChoices (I : Instance) (i : Nat) : List Code :=
  (liveOptions I).flatMap (fun l =>
    .noStop i l :: I.critical.flatMap (fun f => [.firstLoss i l f,.firstDisable i l f]))

def repeatChoices (I : Instance) (i : Nat) : List Code :=
  I.critical.flatMap (fun f =>
    [.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,
      .repeatDisable i true f,.finishActive i false f,.finishActive i true f])

def candleChoices (I : Instance) (i : Nat) : List Code :=
  sourceChoices I i ++ (repeatChoices I i ++ [.finishWaiting i])

def edgeCandidates (I : Instance) : List Code :=
  (List.range (N I)).flatMap (candleChoices I) ++ (liveOptions I).map Code.marking

theorem valid_vertex_finite (I : Instance) (v : Vertex) (hv : vertexValid I v) :
    v∈vertexCandidates I := by
  cases v with
  | boundary i l =>
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by have := hv.1; omega),
      List.mem_map.mpr ⟨l,(live_options_iff I l).mpr hv.2.1,rfl⟩⟩
  | postLoss i z =>
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_range.mpr hv,?_⟩
    cases z <;> simp
  | terminal t =>
    apply List.mem_append_right
    apply List.mem_append_right
    cases t <;> simp

theorem candle_choice_global (I : Instance) (i : Nat) (e : Code)
    (hi : i<N I) (he : e∈candleChoices I i) : e∈edgeCandidates I :=
  List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,he⟩)

theorem physical_edge_finite (I : Instance) (e : Code) (he : PhysicalEdge I e) :
    e∈edgeCandidates I := by
  have guard := he.1
  cases e with
  | noStop i l =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_left
    exact List.mem_flatMap.mpr ⟨l,(live_options_iff I l).mpr guard.2.1,List.mem_cons_self⟩
  | firstLoss i l f =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨l,(live_options_iff I l).mpr guard.2.1,?_⟩
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨f,guard.2.2.1,by simp⟩
  | firstDisable i l f =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨l,(live_options_iff I l).mpr guard.2.1,?_⟩
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨f,guard.2.2.1,by simp⟩
  | repeatLoss i z f =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨f,guard.2.1,?_⟩
    cases z <;> simp
  | repeatDisable i z f =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨f,guard.2.1,?_⟩
    cases z <;> simp
  | finishWaiting i =>
    apply candle_choice_global I i _ guard.1
    exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
  | finishActive i z h =>
    apply candle_choice_global I i _ guard.1
    apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_flatMap.mpr
    refine ⟨h,guard.2.1,?_⟩
    cases z <;> simp
  | marking l =>
    apply List.mem_append_right
    exact List.mem_map.mpr ⟨l,(live_options_iff I l).mpr guard,rfl⟩
  | padding t => exact False.elim guard

theorem flat_length {α β : Type} (xs : List α) (f : α → List β) (n : Nat)
    (len : ∀ x∈xs, (f x).length=n) : (xs.flatMap f).length=xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := len x List.mem_cons_self
    have ht := ih (fun y hy => len y (List.mem_cons_of_mem x hy))
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,hx,ht]
    omega

theorem live_options_length (I : Instance) :
    (liveOptions I).length=I.critical.length+1 := by simp [liveOptions]

theorem vertex_candidates_length (I : Instance) :
    (vertexCandidates I).length =
      (N I+1)*(I.critical.length+1)+2*N I+3 := by
  have a := flat_length (List.range (N I+1))
    (fun i => (liveOptions I).map (Vertex.boundary i)) (I.critical.length+1)
    (by intro i hi; simp [live_options_length])
  have b := flat_length (List.range (N I))
    (fun i => [Vertex.postLoss i false,.postLoss i true]) 2 (by intro i hi; rfl)
  simp only [vertexCandidates,List.length_append,a,b,List.length_range,
    List.length_cons,List.length_nil]
  omega

theorem candle_choices_length (I : Instance) (i : Nat) :
    (candleChoices I i).length =
      (I.critical.length+1)*(1+2*I.critical.length)+6*I.critical.length+1 := by
  have firstall : ∀ l : Live,
      (I.critical.flatMap (fun f => [Code.firstLoss i l f,.firstDisable i l f])).length =
        2*I.critical.length := by
    intro l
    have h := flat_length I.critical
      (fun f => [Code.firstLoss i l f,.firstDisable i l f]) 2
      (by intro x hx; rfl)
    omega
  have a := flat_length (liveOptions I)
    (fun l => Code.noStop i l :: I.critical.flatMap (fun f => [.firstLoss i l f,.firstDisable i l f]))
    (1+2*I.critical.length) (by intro l hl; simp only [List.length_cons,firstall]; omega)
  have b := flat_length I.critical
    (fun f => [Code.repeatLoss i false f,.repeatLoss i true f,.repeatDisable i false f,
      .repeatDisable i true f,.finishActive i false f,.finishActive i true f]) 6
    (by intro f hf; rfl)
  simp only [candleChoices,sourceChoices,repeatChoices,List.length_append,a,b,
    live_options_length,List.length_cons,List.length_nil]
  omega

theorem edge_candidates_length (I : Instance) :
    (edgeCandidates I).length =
      N I*((I.critical.length+1)*(1+2*I.critical.length)+6*I.critical.length+1) +
        (I.critical.length+1) := by
  have a := flat_length (List.range (N I)) (candleChoices I)
    ((I.critical.length+1)*(1+2*I.critical.length)+6*I.critical.length+1)
    (by intro i hi; exact candle_choices_length I i)
  simp only [edgeCandidates,List.length_append,a,List.length_range,
    List.length_map,live_options_length]

theorem mul_constants (a b x : Nat) : (a*x)*(b*x)=(a*b)*(x*x) := by
  calc
    (a*x)*(b*x) = a*(x*(b*x)) := Nat.mul_assoc _ _ _
    _ = a*(b*(x*x)) := by rw [← Nat.mul_assoc x b x,Nat.mul_comm x b,Nat.mul_assoc b x x]
    _ = (a*b)*(x*x) := (Nat.mul_assoc _ _ _).symm

/-- Explicit finite covers prove the graph-size bounds without enumerating tick prices. -/
theorem vertex_quadratic_bound (I : Instance) :
    (vertexCandidates I).length ≤ 32*((N I+1)*(N I+1)) := by
  have hs := instance_critical_bound I
  change I.critical.length ≤ 24*N I+3 at hs
  let A := N I+1
  have ha : 1≤A := by omega
  have hss : I.critical.length+1≤24*A := by omega
  have hprod := Nat.mul_le_mul_left A hss
  have eq : A*(24*A)=24*(A*A) := Nat.mul_left_comm A 24 A
  rw [eq] at hprod
  have ha2 : A≤A*A := by
    have h := Nat.mul_le_mul_left A ha
    simpa using h
  rw [vertex_candidates_length]
  change A*(I.critical.length+1)+2*N I+3≤32*(A*A)
  omega

theorem edge_cubic_bound (I : Instance) :
    (edgeCandidates I).length ≤ 1400*((N I+1)*((N I+1)*(N I+1))) := by
  have hs := instance_critical_bound I
  change I.critical.length≤24*N I+3 at hs
  let A := N I+1
  have ha : 1≤A := by omega
  have hss : I.critical.length+1≤24*A := by omega
  have htt : 1+2*I.critical.length≤48*A := by omega
  have hprod := Nat.mul_le_mul hss htt
  rw [mul_constants] at hprod
  have ha2 : A≤A*A := by
    have h := Nat.mul_le_mul_left A ha
    simpa using h
  have hper : (I.critical.length+1)*(1+2*I.critical.length)+6*I.critical.length+1
      ≤1296*(A*A) := by omega
  have hn : N I≤A := by omega
  have htotal := Nat.mul_le_mul hn hper
  have eq : A*(1296*(A*A))=1296*(A*(A*A)) := by rw [Nat.mul_left_comm]
  rw [eq] at htotal
  have ha3 : A≤A*(A*A) := by
    have h := Nat.mul_le_mul_right (A*A) ha
    have hh : A*A≤A*(A*A) := by simpa using h
    omega
  rw [edge_candidates_length]
  change N I*((I.critical.length+1)*(1+2*I.critical.length)+6*I.critical.length+1)+
    (I.critical.length+1)≤1400*(A*(A*A))
  omega

end Weighted
end Ohlc
