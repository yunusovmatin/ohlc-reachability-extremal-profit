import Ohlc.PreparationEdges

set_option autoImplicit false
namespace Ohlc
namespace Preparation
open Weighted Tropical

def liveOptions (I : Instance) (C : Cache I) : List Live := .waiting::C.critical.map Live.active
def vertexCandidates (I : Instance) (C : Cache I) : List Vertex :=
  (List.range (C.size+1)).flatMap (fun i => (liveOptions I C).map (.boundary i)) ++
  ((List.range C.size).flatMap (fun i => [.postLoss i false,.postLoss i true]) ++
    [.terminal .live,.terminal .nonloss,.terminal .loss])
def sourceChoices (I : Instance) (C : Cache I) (i : Nat) : List Code :=
  (liveOptions I C).flatMap (fun l => .noStop i l ::
    C.critical.flatMap (fun f => [.firstLoss i l f,.firstDisable i l f]))
def repeatChoices (I : Instance) (C : Cache I) (i : Nat) : List Code :=
  C.critical.flatMap (fun f => [.repeatLoss i false f,.repeatLoss i true f,
    .repeatDisable i false f,.repeatDisable i true f,.finishActive i false f,.finishActive i true f])
def candleChoices (I : Instance) (C : Cache I) (i : Nat) : List Code :=
  sourceChoices I C i ++ (repeatChoices I C i ++ [.finishWaiting i])
def candidates (I : Instance) (C : Cache I) (c : Component) : List Code :=
  (List.range C.size).flatMap (candleChoices I C) ++ (liveOptions I C).map Code.marking ++
    if mayPad c then [.padding c.terminal] else []

theorem live_options_agree (I : Instance) (C : Cache I) : liveOptions I C=Weighted.liveOptions I := by
  simp only [liveOptions,Weighted.liveOptions,C.critical_eq]
theorem vertex_candidates_agree (I : Instance) (C : Cache I) : vertexCandidates I C=Weighted.vertexCandidates I := by
  simp only [vertexCandidates,Weighted.vertexCandidates,live_options_agree,C.size_eq]
theorem source_choices_agree (I : Instance) (C : Cache I) (i : Nat) : sourceChoices I C i=Weighted.sourceChoices I i := by
  simp only [sourceChoices,Weighted.sourceChoices,live_options_agree,C.critical_eq]
theorem repeat_choices_agree (I : Instance) (C : Cache I) (i : Nat) : repeatChoices I C i=Weighted.repeatChoices I i := by
  simp only [repeatChoices,Weighted.repeatChoices,C.critical_eq]
theorem candle_choices_agree (I : Instance) (C : Cache I) : candleChoices I C=Weighted.candleChoices I := by
  funext i
  simp only [candleChoices,Weighted.candleChoices,source_choices_agree,repeat_choices_agree]
theorem candidates_agree (I : Instance) (C : Cache I) (c : Component) : candidates I C c=paddedCandidates I c := by
  simp only [candidates,candle_choices_agree,live_options_agree,C.size_eq,paddedCandidates,edgeCandidates,List.append_assoc]

theorem bool_decide (b : Bool) (P : Prop) [Decidable P] (h : b=true ↔ P) : b=decide P := by
  cases b <;> by_cases hp : P <;> simp_all

def filtered (I : Instance) (C : Cache I) : List Vertex → Work (List Vertex)
  | [] => ⟨[],1⟩
  | v::vs =>
    let test := validVertex I C v
    let tail := filtered I C vs
    ⟨if test.value then v::tail.value else tail.value,test.charge+tail.charge+3⟩

theorem filtered_value (I : Instance) (C : Cache I) (vs : List Vertex) :
    (filtered I C vs).value=vs.filter (fun v => decide (vertexValid I v)) := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have h := bool_decide _ _ (vertex_value I C v)
    simp only [filtered,List.filter_cons,ih,h]

theorem filtered_charge (I : Instance) (C : Cache I) (vs : List Vertex) :
    (filtered I C vs).charge≤vs.length*(3*C.critical.length+6*C.bars.length+17)+1 := by
  induction vs with
  | nil => simp [filtered]
  | cons v vs ih =>
    have test := vertex_charge I C v
    dsimp only [filtered]
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

def vertices (I : Instance) (C : Cache I) : List Vertex :=
  Scatter.uniqueFast (filtered I C (vertexCandidates I C)).value
theorem vertices_agree (I : Instance) (C : Cache I) : vertices I C=Bridge.vertices I := by
  simp only [vertices,filtered_value,vertex_candidates_agree,Scatter.unique_fast_agrees,Bridge.vertices]

def step (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) : Scatter.Matrices vs.length :=
  let checked := evaluateEdge I C c pad e
  if allowed : checked.value.allowed=true then
    let legal := (edge_allowed I C c pad e).mp allowed
    let a := Scatter.lookup I vs agree checked.value.origin (by
      rw [(edge_fields I C c pad e).1]; exact Bridge.legal_source I c pad e legal)
    let b := Scatter.lookup I vs agree checked.value.destination (by
      rw [(edge_fields I C c pad e).2.1]; exact Bridge.legal_target I c pad e legal)
    let w := .finite (Bridge.sign neg checked.value.gain)
    if checked.value.units=0 then
      ⟨Scatter.setCell D.zero a b (choose (entries D.zero a b) w),D.one⟩
    else ⟨D.zero,Scatter.setCell D.one a b (choose (entries D.one a b) w)⟩
  else D

theorem step_agrees (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) :
    step I C c pad neg vs agree D e=Scatter.step I c pad neg vs agree D e := by
  have legal := edge_allowed I C c pad e
  have fields := edge_fields I C c pad e
  by_cases h : Bridge.Legal I c pad e
  · have yes := legal.mpr h
    simp only [step,Scatter.step,dif_pos yes,dif_pos h,fields.1,fields.2.1,fields.2.2.1,fields.2.2.2]
  · have no : ¬ (evaluateEdge I C c pad e).value.allowed=true := fun hh => h (legal.mp hh)
    simp only [step,Scatter.step,dif_neg no,dif_neg h]

def loop (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : List Code → Scatter.Matrices vs.length → Scatter.Matrices vs.length
  | [],D => D
  | e::es,D => loop I C c pad neg vs agree es (step I C c pad neg vs agree D e)

theorem loop_agrees (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (es : List Code) (D : Scatter.Matrices vs.length) :
    loop I C c pad neg vs agree es D=Scatter.loop I c pad neg vs agree es D := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih => simp only [loop,Scatter.loop,step_agrees,ih]

def prepare (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : Scatter.Matrices vs.length :=
  loop I C c pad neg vs agree (candidates I C c) (Scatter.empty vs.length)

theorem prepare_agrees (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    prepare I C c pad neg vs agree=Scatter.prepare I c pad neg vs agree := by
  simp only [prepare,Scatter.prepare,candidates_agree,loop_agrees]

end Preparation
end Ohlc
