import WitnessCertificate.Verify
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace Ohlc.WitnessCertificate
open Storage Arena Bit Witness Weighted Tropical WitnessIntegration
attribute [local irreducible] WitnessFinish.construct ProvenancePass.complete sourceOf

theorem query_exact_cast {w n m : Nat} (large : 12<2^w) (id : Fin 10) (d : Source n)
    (t : Nat) (img : QueryImage w) (eq : n=m) (exactness : QueryExact large id d t img) :
    QueryExact large id (cast (congrArg Source eq) d) t img := by
  subst m
  exact exactness

theorem query_exact_checks {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10) (img : QueryImage w)
    (d : Source (Bridge.vertices I).length)
    (sourceOK : Correct I (TenStore.componentAt id) true (TenStore.signAt id) d)
    (exactness : QueryExact large id d (budget I.params (TenStore.componentAt id)) img)
    (raw : Weight)
    (score : rootWeight (runCore d (budget I.params (TenStore.componentAt id))).terminal=raw) :
    queryCheck I large id img raw=true := by
  let c := TenStore.componentAt id
  let t := budget I.params c
  let state := core d t
  have h : HeaderOK large id img.hdr := by
    refine ⟨exactness.identity,exactness.component,exactness.sign,exactness.padding,?_⟩
    rw [exactness.dimension,exactness.root]
    rfl
  have size : img.cells.length=(img.hdr.stages.val+2)*(img.hdr.dimension.val*img.hdr.dimension.val) := by
    rw [exactness.dimension]
    exact exactness.length
  have shape : QueryShape I large id img := ⟨h,exactness.dimension,exactness.budget,size⟩
  have good := core_correct I c true (TenStore.signAt id) d sourceOK t
  have nodes : checkDecodedNodes I c true (TenStore.signAt id) state.pool.layers.length
      (poolImage state.pool)=true := by
    rw [decoded_node_check_exact]
    exact (check_pool_iff I c true (TenStore.signAt id) state.pool).mpr good.1
  have term : (runCore d t).terminal=state.roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I c] := by
    unfold runCore
    rw [sourceOK.start,sourceOK.finish]
    rfl
  rw [queryCheck,if_pos shape]
  dsimp only
  rw [exactness.pool,exactness.root,exactness.stages]
  change (_ && _) = true
  rw [nodes]
  cases e : (runCore d t).terminal with
  | none =>
    change decide (raw=.infinity)=true
    rw [e] at score
    exact decide_eq_true score.symm
  | some r =>
    have found : state.roots.cells[Bridge.sourceIndex I][Bridge.terminalIndex I c]=some r := term.symm.trans e
    obtain ⟨a,lookup,start,finish,count,gain⟩ :=
      good.2 (Bridge.sourceIndex I) (Bridge.terminalIndex I c) r found
    have root : checkFiniteRoot (decodedNode state.pool.layers.length (poolImage state.pool))
        (Bridge.sourceIndex I) (Bridge.terminalIndex I c) t ⟨r,t⟩=true := by
      have num : a.count=t := count.trans (core_count d t)
      apply (check_finite_root_iff _ _ _ _ _).mpr
      exact ⟨a,(decoded_node_exact state.pool r.reference).trans lookup,start,finish,num,num,gain⟩
    rw [e] at score
    change (checkFiniteRoot _ _ _ _ _ && decide (raw=.finite r.gain))=true
    rw [Bool.and_eq_true]
    exact ⟨root,decide_eq_true score.symm⟩

theorem actual_query_accepted (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    independentlyCheck I b fit id (routedQuery I b fit (WitnessFinish.construct I b fit) rfl id)=true := by
  rw [routed_query_eq]
  let c := TenStore.componentAt id
  let neg := TenStore.signAt id
  let t := budget I.params c
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  let canonical := cast (congrArg Source r.canonical) d
  have exactness := query_exact_cast _ id d t _ r.canonical (constructed_query_exact I b fit id)
  have sourceOK : Correct I c true neg canonical := complete_source_correct I b fit c true neg
  have core : runCore canonical t=runQuery I b fit c true neg t := (run_core_cast r.canonical d t).symm
  unfold independentlyCheck
  apply query_exact_checks I _ id _ canonical sourceOK exactness
  rw [core,independent_score]
  exact run_query_raw I b fit c neg

end Ohlc.WitnessCertificate

