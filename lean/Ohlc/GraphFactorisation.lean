import Ohlc.GraphLocalPlans

set_option autoImplicit false

namespace Ohlc
namespace Weighted

def finishVertex (i : Nat) : Finish → Vertex
  | .live l => .boundary i l
  | .disabled t => .terminal t

def PostFactor (I : Instance) (i : Nat) (z : Bool) (es : List Code)
    (v : Vertex) (c : Nat) (w : Int) : Prop :=
  ∃ ms out rest rc rw,
    PostPlan I.params (bar I i) I.critical z ms out ∧
    PhysicalWalk I (finishVertex (i+1) out) rest v rc rw ∧
    c=ms.length+rc ∧ w=gains I.params ms+rw ∧
    walkPeaks es=ms++walkPeaks rest

theorem post_factorisation (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) (i : Nat) (z : Bool)
    (start : u=.postLoss i z) (t : Terminal) (last : v=.terminal t) :
    PostFactor I i z es v c w := by
  induction walk generalizing i z with
  | nil =>
    rw [last] at start
    contradiction
  | @cons e es v c w edge tail ih =>
    have guard := edge.1
    cases e with
    | noStop j l => simp [source] at start
    | firstLoss j l f => simp [source] at start
    | firstDisable j l f => simp [source] at start
    | marking l => simp [source] at start
    | padding t => exact False.elim guard
    | repeatLoss j zz f =>
      have inj : j=i ∧ zz=z := by simpa [source] using start
      obtain ⟨hi,hz⟩ := inj
      subst j; subst zz
      obtain ⟨ms,out,rest,rc,rw,plan,remaining,hc,hw,hpeaks⟩ :=
        ih i (z || decide (f=(bar I i).H)) rfl last
      refine ⟨f::ms,out,rest,rc,rw,
        .loss z f ms out guard.2.1 guard.2.2.1 guard.2.2.2 plan,
        remaining,?_,?_,?_⟩
      · simp only [resource,List.length_cons]; omega
      · simp only [weight,gains]; rw [hw,Int.add_assoc]
      · simp only [walkPeaks,List.flatMap_cons,codePeaks,List.singleton_append]
        simpa only [walkPeaks,List.cons_append] using congrArg (List.cons f) hpeaks
    | repeatDisable j zz f =>
      have inj : j=i ∧ zz=z := by simpa [source] using start
      obtain ⟨hi,hz⟩ := inj
      subst j; subst zz
      exact ⟨[f],.disabled (exitTerminal I.params f),es,c,w,
        .disable z f guard.2.1 guard.2.2,tail,
        by simp [resource],by simp [weight,gains],
        by simp [walkPeaks,codePeaks]⟩
    | finishWaiting j =>
      have inj : j=i ∧ true=z := by simpa [source] using start
      obtain ⟨hi,hz⟩ := inj
      subst j; subst z
      exact ⟨[],.live .waiting,es,c,w,.waiting guard.2,tail,
        rfl,by simp [weight,gains],rfl⟩
    | finishActive j zz h =>
      have inj : j=i ∧ zz=z := by simpa [source] using start
      obtain ⟨hi,hz⟩ := inj
      subst j; subst zz
      exact ⟨[],.live (.active h),es,c,w,
        .active z h guard.2.1 guard.2.2.1
          ⟨guard.2.2.2.1,guard.2.2.2.2.1⟩ guard.2.2.2.2.2,
        tail,rfl,by simp [weight,gains],rfl⟩

def CandleFactor (I : Instance) (i : Nat) (l : Live) (es : List Code)
    (v : Vertex) (c : Nat) (w : Int) : Prop :=
  i<N I ∧ ∃ ms out rest rc rw,
    CandlePlan I.params (bar I i) I.critical l ms out ∧
    PhysicalWalk I (finishVertex (i+1) out) rest v rc rw ∧
    c=ms.length+rc ∧ w=gains I.params ms+rw ∧
    walkPeaks es=ms++walkPeaks rest

theorem boundary_factorisation (I : Instance)
    {u v : Vertex} {es : List Code} {c : Nat} {w : Int}
    (walk : PhysicalWalk I u es v c w) (i : Nat) (l : Live)
    (start : u=.boundary i l) (t : Terminal) (last : v=.terminal t) :
    CandleFactor I i l es v c w ∨
      (i=N I ∧ v=.terminal .live ∧ es=[.marking l] ∧
        c=0 ∧ w=mark I.params (boundaryPrice I (N I)) l) := by
  cases walk with
  | nil =>
    rw [last] at start
    contradiction
  | @cons e es v c w edge tail =>
    have guard := edge.1
    cases e with
    | repeatLoss j z f => simp [source] at start
    | repeatDisable j z f => simp [source] at start
    | finishWaiting j => simp [source] at start
    | finishActive j z h => simp [source] at start
    | padding t => exact False.elim guard
    | noStop j ll =>
      have inj : j=i ∧ ll=l := by simpa [source] using start
      obtain ⟨hi,hl⟩ := inj
      subst j; subst ll
      exact Or.inl ⟨guard.1,[],.live (noStopTarget I.params (bar I i) l),es,c,w,
        .noStop guard.2.2,tail,rfl,by simp [weight,gains],rfl⟩
    | firstLoss j ll f =>
      have inj : j=i ∧ ll=l := by simpa [source] using start
      obtain ⟨hi,hl⟩ := inj
      subst j; subst ll
      obtain ⟨ms,out,rest,rc,rw,plan,remaining,hc,hw,hpeaks⟩ :=
        post_factorisation I tail i (firstHigh (bar I i) l f) rfl t last
      refine Or.inl ⟨guard.1,f::ms,out,rest,rc,rw,
        .loss f ms out guard.2.2.1 guard.2.2.2.1 guard.2.2.2.2 plan,
        remaining,?_,?_,?_⟩
      · simp only [resource,List.length_cons]; omega
      · simp only [weight,gains]; rw [hw,Int.add_assoc]
      · simp only [walkPeaks,List.flatMap_cons,codePeaks,List.singleton_append]
        simpa only [walkPeaks,List.cons_append] using congrArg (List.cons f) hpeaks
    | firstDisable j ll f =>
      have inj : j=i ∧ ll=l := by simpa [source] using start
      obtain ⟨hi,hl⟩ := inj
      subst j; subst ll
      exact Or.inl ⟨guard.1,[f],.disabled (exitTerminal I.params f),es,c,w,
        .disable f guard.2.2.1 guard.2.2.2,tail,
        by simp [resource],by simp [weight,gains],
        by simp [walkPeaks,codePeaks]⟩
    | marking ll =>
      have inj : N I=i ∧ ll=l := by simpa [source] using start
      obtain ⟨hi,hl⟩ := inj
      subst i; subst ll
      have ht := physical_terminal_walk I tail .live rfl
      obtain ⟨rfl,hv,rfl,rfl⟩ := ht
      exact Or.inr ⟨rfl,hv,rfl,rfl,by simp [weight]⟩

end Weighted
end Ohlc
