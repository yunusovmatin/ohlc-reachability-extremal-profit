import WitnessCertificate.NodeCheck
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical PowerStore

def QueryShape {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10) (a : QueryImage w) : Prop :=
  HeaderOK large id a.hdr ∧ a.hdr.dimension.val=(Bridge.vertices I).length ∧
  a.hdr.budget.val=budget I.params (TenStore.componentAt id) ∧
  a.cells.length=(a.hdr.stages.val+2)*(a.hdr.dimension.val*a.hdr.dimension.val)

instance {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10) (a : QueryImage w) :
    Decidable (QueryShape I large id a) := by
  unfold QueryShape
  infer_instance

def queryCheck {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10) (a : QueryImage w)
    (raw : Weight) : Bool :=
  if QueryShape I large id a then
    let n := (Bridge.vertices I).length
    let d := a.hdr.stages.val
    let c := TenStore.componentAt id
    match decodeCells large n d a.cells,parseRoot large n d a.hdr.terminal with
    | some cells,some root =>
      checkDecodedNodes I c true (TenStore.signAt id) d cells &&
        match root with
        | none => decide (raw=.infinity)
        | some r => checkFiniteRoot (decodedNode d cells) (Bridge.sourceIndex I)
            (Bridge.terminalIndex I c) (budget I.params c) r &&
            decide (raw=.finite r.root.gain)
    | _,_ => false
  else false

def independentlyCheck (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) : Bool :=
  queryCheck I (widened_large (global_large I b)) id a
    (actualNumerical I b fit (TenStore.componentAt id) (TenStore.signAt id)).value

theorem independent_score (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    (actualNumerical I b fit (TenStore.componentAt id) (TenStore.signAt id)).value=
      componentRaw I (TenStore.componentAt id) (TenStore.signAt id) := by
  rw [(actual_numerical_basic I b fit _ _).1]
  rw [Arithmetic.query_preparation_scalar,Preparation.scalar_agrees,Scatter.scalar_agrees]
  exact congrArg (fun f=>f (Bridge.sourceIndex I) (Bridge.terminalIndex I (TenStore.componentAt id)))
    (query_optimum I _ true _ _).symm

theorem query_check_sound {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (a : QueryImage w) (raw : Weight) (ok : queryCheck I large id a raw=true) :
    let n := (Bridge.vertices I).length
    let c := TenStore.componentAt id
    QueryShape I large id a ∧
      ((parseRoot large n a.hdr.stages.val a.hdr.terminal=some none ∧ raw=.infinity) ∨
      ∃ r, parseRoot large n a.hdr.stages.val a.hdr.terminal=some (some r) ∧
        raw=.finite r.root.gain ∧
        Bridge.Reach I c true (TenStore.signAt id)
          (Bridge.decode I (Bridge.sourceIndex I)) (Bridge.decode I (Bridge.terminalIndex I c))
          (budget I.params c) r.root.gain) := by
  dsimp only
  by_cases shape : QueryShape I large id a
  · refine ⟨shape,?_⟩
    rw [queryCheck,if_pos shape] at ok
    dsimp only at ok
    cases e : decodeCells large (Bridge.vertices I).length a.hdr.stages.val a.cells with
    | none => simp [e] at ok
    | some cells =>
      cases f : parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal with
      | none => simp [e,f] at ok
      | some root =>
        cases root with
        | none =>
          simp only [e,f,Bool.and_eq_true,decide_eq_true_eq] at ok
          exact Or.inl ⟨rfl,ok.2⟩
        | some r =>
          simp only [e,f,Bool.and_eq_true,decide_eq_true_eq] at ok
          obtain ⟨nodes,root,gain⟩ := ok
          exact Or.inr ⟨r,rfl,gain,decoded_checks_attain I _ true _ _ cells nodes _ _ _ r root⟩
  · simp [queryCheck,shape] at ok

theorem checked_query_physical (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (pass : independentlyCheck I b fit id a=true)
    (gap : GaplessFrom I.first.O I.bars) (r : RootClaim (Bridge.vertices I).length)
    (present : parseRoot (widened_large (global_large I b)) (Bridge.vertices I).length
      a.hdr.stages.val a.hdr.terminal=some (some r)) :
    let c := TenStore.componentAt id
    let profit := Bridge.sign (TenStore.signAt id) r.root.gain
    componentRaw I c (TenStore.signAt id)=.finite r.root.gain ∧
    ∃ es completed, ∃ e : DetailedExecution I,
      Accepted I c (stripPadding es) completed profit ∧
      budget I.params c=completed+paddingCount es ∧
      schedulePeaks I.params Ohlc.initial e.ticks=walkPeaks es ∧
      e.terminal.control.completed=completed ∧
      terminalControl c.terminal completed e.terminal.control ∧
      objective I.params c e.finalPrice e.terminal=profit := by
  have sound := (query_check_sound I _ id a _ pass).2
  rcases sound with no | yes
  · rw [present] at no
    cases no.1
  · obtain ⟨claim,found,cost,walk⟩ := yes
    rw [present] at found
    have eq := Option.some.inj (Option.some.inj found)
    subst claim
    dsimp only
    refine ⟨(independent_score I b fit id).symm.trans cost,?_⟩
    obtain ⟨es,w,edges,gain⟩ := walk
    rw [Bridge.decode_source_index,Bridge.decode_terminal_index] at edges
    have pe : PaddedWalk I (TenStore.componentAt id) sourceVertex es
        (.terminal (TenStore.componentAt id).terminal) (budget I.params (TenStore.componentAt id)) w := edges
    have phys : Bridge.sign (TenStore.signAt id) r.root.gain=w := by
      rw [gain,sign_involution]
    rw [phys]
    obtain ⟨completed,accepted,total⟩ := erase_to_accepted I _ es w pe
    obtain ⟨e,peaks,done,kind,score,_⟩ :=
      accepted_tagged_soundness I _ gap (stripPadding es) completed w accepted
    exact ⟨es,completed,e,accepted,total,peaks.trans (padding_preserves_peak_list es),done,kind,score⟩

theorem query_rejects_altered_gain {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (a altered : QueryImage w) (raw : Weight) (r : RootClaim (Bridge.vertices I).length)
    (ok : queryCheck I large id a raw=true)
    (present : parseRoot large (Bridge.vertices I).length a.hdr.stages.val a.hdr.terminal=some (some r))
    (tampered : parseRoot large (Bridge.vertices I).length altered.hdr.stages.val altered.hdr.terminal=
      some (some {r with root:={r.root with gain:=r.root.gain+1}})) :
    queryCheck I large id altered raw=false := by
  have gain_of := fun img (pass : queryCheck I large id img raw=true) claim
      (found : parseRoot large (Bridge.vertices I).length img.hdr.stages.val img.hdr.terminal=some (some claim)) => by
    have checked := (query_check_sound I large id img raw pass).2
    have goal : raw=.finite claim.root.gain := by
      rcases checked with no | ⟨r,h,cost,_⟩
      · rw [found] at no
        cases no.1
      · rw [found] at h
        have eq := Option.some.inj (Option.some.inj h)
        subst r
        exact cost
    exact goal
  cases e : queryCheck I large id altered raw
  · rfl
  · have f := gain_of a ok r present
    have g := gain_of altered e _ tampered
    rw [f] at g
    have bad := Weight.finite.inj g
    change r.root.gain=r.root.gain+1 at bad
    omega

end Ohlc.WitnessCertificate

