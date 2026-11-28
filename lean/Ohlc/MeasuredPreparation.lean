import Ohlc.CandidateBounds

set_option autoImplicit false
namespace Ohlc
namespace Arithmetic
open Preparation Weighted Tropical

def vertexMember (x : Vertex) : List Vertex → Work Bool
  | [] => ⟨false,1⟩
  | y::ys => if x=y then ⟨true,8⟩ else let rest := vertexMember x ys; ⟨rest.value,rest.charge+8⟩
theorem vertex_member_value (x : Vertex) (xs : List Vertex) : (vertexMember x xs).value=true ↔ x∈xs := by
  induction xs with
  | nil => simp [vertexMember]
  | cons y ys ih => by_cases eq : x=y <;> simp [vertexMember,eq,ih,List.mem_cons]
theorem vertex_member_charge (x : Vertex) (xs : List Vertex) :
    (vertexMember x xs).charge=Scatter.memberCharge x xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => by_cases eq : x=y <;> simp [vertexMember,Scatter.memberCharge,eq,ih,Nat.add_comm]

def uniqueWork : List Vertex → Work (List Vertex)
  | [] => ⟨[],1⟩
  | x::xs =>
    let tail := uniqueWork xs
    let member := vertexMember x tail.value
    ⟨if member.value then tail.value else x::tail.value,tail.charge+member.charge+3⟩
theorem unique_work_value (xs : List Vertex) : (uniqueWork xs).value=Scatter.uniqueFast xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq := Preparation.bool_decide _ _ (vertex_member_value x (uniqueWork xs).value)
    simp only [uniqueWork,Scatter.uniqueFast]
    rw [eq]
    simp only [decide_eq_true_eq,ih]
theorem unique_work_charge (xs : List Vertex) : (uniqueWork xs).charge=Scatter.uniqueCharge xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [uniqueWork,Scatter.uniqueCharge,vertex_member_charge,unique_work_value,ih]

def verticesWork (I : Instance) (C : Cache I) : Work (List Vertex) :=
  let raw := vertexWork I C
  let filtered := Preparation.filtered I C raw.value
  let unique := uniqueWork filtered.value
  ⟨unique.value,raw.charge+filtered.charge+unique.charge+5⟩
theorem vertices_work_value (I : Instance) (C : Cache I) : (verticesWork I C).value=Preparation.vertices I C := by
  simp only [verticesWork,vertex_work_value,unique_work_value,Preparation.vertices]
theorem vertices_work_agree (I : Instance) (C : Cache I) : (verticesWork I C).value=Bridge.vertices I := by
  rw [vertices_work_value]; exact Preparation.vertices_agree I C

def lookupWork (xs : List Vertex) (x : Vertex) (mem : x∈xs) : Work (Fin xs.length) :=
  match xs with
  | [] => False.elim (List.not_mem_nil mem)
  | y::ys => if eq : x=y then ⟨⟨0,by simp⟩,8⟩ else
      let tail := lookupWork ys x ((List.mem_cons.mp mem).resolve_left eq)
      ⟨tail.value.succ,tail.charge+8⟩
theorem lookup_work_value (xs : List Vertex) (x : Vertex) (mem : x∈xs) :
    (lookupWork xs x mem).value=Bridge.locate xs x mem := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih => by_cases eq : x=y <;> simp [lookupWork,Bridge.locate,eq,ih]
theorem lookup_work_charge (xs : List Vertex) (x : Vertex) (mem : x∈xs) :
    (lookupWork xs x mem).charge=Scatter.lookupCharge x xs := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil mem)
  | cons y ys ih => by_cases eq : x=y <;> simp [lookupWork,Scatter.lookupCharge,eq,ih,Nat.add_comm]

def stepWork (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) : Work (Scatter.Matrices vs.length) :=
  let checked := evaluateEdge I C c pad e
  if allowed : checked.value.allowed=true then
    let legal := (edge_allowed I C c pad e).mp allowed
    let a := lookupWork vs checked.value.origin (by
      rw [agree,(edge_fields I C c pad e).1]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_source I c pad e legal))
    let b := lookupWork vs checked.value.destination (by
      rw [agree,(edge_fields I C c pad e).2.1]; exact (Bridge.vertex_mem I _).mpr (Bridge.legal_target I c pad e legal))
    let w := .finite (Bridge.sign neg checked.value.gain)
    let result := if checked.value.units=0 then
      ⟨Scatter.setCell D.zero a.value b.value (choose (entries D.zero a.value b.value) w),D.one⟩
      else ⟨D.zero,Scatter.setCell D.one a.value b.value (choose (entries D.one a.value b.value) w)⟩
    ⟨result,checked.charge+a.charge+b.charge+4*vs.length+24⟩
  else ⟨D,checked.charge+24⟩
theorem step_work_value (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) :
    (stepWork I C c pad neg vs agree D e).value=Preparation.step I C c pad neg vs agree D e := by
  by_cases allowed : (evaluateEdge I C c pad e).value.allowed=true
  · simp only [stepWork,Preparation.step,dif_pos allowed,lookup_work_value,Scatter.lookup]
  · simp only [stepWork,Preparation.step,dif_neg allowed]
theorem step_work_charge (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (D : Scatter.Matrices vs.length) (e : Code) :
    (stepWork I C c pad neg vs agree D e).charge=Preparation.edgeStepCharge I C c pad vs e := by
  by_cases allowed : (evaluateEdge I C c pad e).value.allowed=true
  · unfold stepWork
    rw [dif_pos allowed]
    simp only [lookup_work_charge,Preparation.edgeStepCharge,allowed,ite_true]
    omega
  · unfold stepWork
    rw [dif_neg allowed]
    simp [Preparation.edgeStepCharge,allowed]

def loopWork (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : List Code → Scatter.Matrices vs.length → Work (Scatter.Matrices vs.length)
  | [],D => ⟨D,1⟩
  | e::es,D =>
    let head := stepWork I C c pad neg vs agree D e
    let tail := loopWork I C c pad neg vs agree es head.value
    ⟨tail.value,head.charge+tail.charge+1⟩
theorem loop_work_value (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (es : List Code) (D : Scatter.Matrices vs.length) :
    (loopWork I C c pad neg vs agree es D).value=Preparation.loop I C c pad neg vs agree es D := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih => simp only [loopWork,Preparation.loop,ih,step_work_value]
theorem loop_work_charge (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) (es : List Code) (D : Scatter.Matrices vs.length) :
    (loopWork I C c pad neg vs agree es D).charge=Preparation.edgeLoopCharge I C c pad vs es+es.length+1 := by
  induction es generalizing D with
  | nil => rfl
  | cons e es ih => simp only [loopWork,Preparation.edgeLoopCharge,step_work_charge,ih,List.length_cons]; omega

def prepareWork (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : Work (Scatter.Matrices vs.length) :=
  let edges := candidatesWork I C c
  let size := lengthWork vs
  let result := loopWork I C c pad neg vs agree edges.value (Scatter.empty vs.length)
  ⟨result.value,edges.charge+size.charge+2*(size.value*size.value)+result.charge+4⟩
theorem prepare_work_value (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) :
    (prepareWork I C c pad neg vs agree).value=Preparation.prepare I C c pad neg vs agree := by
  simp only [prepareWork,Preparation.prepare,loop_work_value,candidates_work_value]

end Arithmetic
end Ohlc
