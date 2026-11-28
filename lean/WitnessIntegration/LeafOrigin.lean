import WitnessIntegration.Provenance
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessIntegration
open Weighted Tropical Witness Bit

def Origins {n : Nat} (d : Source n) (pool : Pool n) : Prop :=
  ∀key node e, pool.lookup key=some node → node.instruction=.edge e →
    d.pick (decide (node.count=1)) node.start node.finish=some (e,node.gain)

theorem origin_extend {n : Nat} (d : Source n) (pool : Pool n) (layer : Layer n)
    (old : Origins d pool)
    (new : ∀(i j : Fin n) node e, layer[i][j]=some node → node.instruction=.edge e →
      d.pick (decide (node.count=1)) node.start node.finish=some (e,node.gain)) :
    Origins d (pool.extend layer) := by
  intro key node e found kind
  cases key with
  | inl k => exact old (.inl k) node e found kind
  | inr key =>
    rcases key with ⟨s,i,j⟩
    by_cases prev : s<pool.layers.length
    · rw [lookup_old_stage pool layer s i j prev] at found
      exact old _ _ _ found kind
    · have h := lookup_stage_bound (pool.extend layer) s i j node found
      change s<(pool.layers++[layer]).length at h
      simp only [List.length_append,List.length_singleton] at h
      have eq : s=pool.layers.length := by omega
      subst s
      rw [lookup_new_stage] at found
      exact new i j node e found kind

theorem initial_origins {n : Nat} (d : Source n) : Origins d (initial d) := by
  intro key node e found kind
  cases key with
  | inr k => simp [initial,Pool.lookup] at found
  | inl k =>
    change ((zeroTable d).lookup k).map (Node.mapRefs Sum.inl)=some node at found
    obtain ⟨v,look,rfl⟩ := Option.map_eq_some_iff.mp found
    rcases k with ⟨flag,i,j⟩
    cases flag
    · change (zeroTable d).lookup (edgeKey i j)=some v at look
      rw [zero_edge_lookup,Option.map_eq_some_iff] at look
      obtain ⟨⟨z,w⟩,pick,rfl⟩ := look
      cases kind
      exact pick
    · change (zeroTable d).lookup (pathKey i j)=some v at look
      have path : pathData d.zero (Efficient.closure d.zero (fun k => d.ranks[k])) i j=some v := by
        simpa [ZeroTable.lookup,zeroTable,zeroPaths,pathKey] using look
      unfold pathData at path
      split at path
      · contradiction
      · cases path; cases kind
      · cases path; cases kind

theorem unit_origins {n : Nat} (d : Source n) (pool : Pool n) (old : Origins d pool) :
    Origins d (install pool (unit d) 1).pool := by
  apply origin_extend d pool _ old
  intro i j node e found kind
  rw [unit_cell,Option.map_eq_some_iff] at found
  obtain ⟨⟨z,w⟩,pick,rfl⟩ := found
  cases kind
  exact pick

theorem product_origins {n : Nat} (d : Source n) (pool : Pool n) (old : Origins d pool)
    (a b : Roots n) : Origins d (multiply pool a b).pool := by
  apply origin_extend d pool _ old
  intro i j node e found kind
  rw [product_layer_cell,Option.map_eq_some_iff] at found
  obtain ⟨p,_,rfl⟩ := found
  cases kind

theorem power_origins {n : Nat} (d : Source n) (pool : Pool n) (old : Origins d pool)
    (base : Roots n) (t : Nat) : Origins d (Witness.power pool base t).pool := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases zero : t=0
    · subst t
      rw [Witness.power,dif_pos rfl]
      apply origin_extend d pool _ old
      intro i j node e found kind
      rw [identity_layer_cell] at found
      split at found
      · cases found; cases kind
      · contradiction
    · have half := ih (t/2) (Nat.div_lt_self (by omega) (by decide))
      let h := Witness.power pool base (t/2)
      have square := product_origins d h.pool half h.roots h.roots
      rw [Witness.power,dif_neg zero]
      dsimp only
      split
      · exact square
      · exact product_origins d _ square _ _

theorem core_origins {n : Nat} (d : Source n) (t : Nat) : Origins d (core d t).pool := by
  let p := initial d
  let z := zeroRoots p.zero
  have orig := initial_origins d
  by_cases zero : t=0
  · rw [core,if_pos zero]
    exact orig
  · let u := install p (unit d) 1
    let left := multiply u.pool z u.roots
    let blk := multiply left.pool left.roots z
    have origUnit := unit_origins d p orig
    have origLeft := product_origins d u.pool origUnit z u.roots
    have origBlk := product_origins d left.pool origLeft left.roots z
    rw [core,if_neg zero]
    exact power_origins d blk.pool origBlk blk.roots t

theorem pick_cast {n m : Nat} (eq : n=m) (d : Source n) (one : Bool) (i j : Fin m) :
    (cast (congrArg Source eq) d).pick one i j=d.pick one (Fin.cast eq.symm i) (Fin.cast eq.symm j) := by
  subst m
  rfl

theorem run_query_leaf_origin (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (pad neg : Bool) (t : Nat) (key : Ref (Bridge.vertices I).length)
    (node : Node (Bridge.vertices I).length (Ref (Bridge.vertices I).length)) (e : Code)
    (found : (runQuery I b fit c pad neg t).state.pool.lookup key=some node) (kind : node.instruction=.edge e) :
    let r := ProvenancePass.complete I b fit c pad neg
    let one := decide (node.count=1)
    ∃ trail p,
      ProvenancePass.Traversed r.state.heap (Arena.global_large I b) (CandidateArena.prepareStored I b fit c).state.ptr r.state.ptr trail ∧
      trail.map Prod.snd=CandidateArena.reference I c ∧ (p,e)∈trail ∧ p.val<r.state.heap.next ∧
      (ProvenancePass.leaf I b c r one node.start node.finish).value=some (p,e,node.gain) ∧
      Bridge.adjacency I c pad neg (ProvenancePass.units one) node.start node.finish=.finite node.gain ∧
      Bridge.Legal I c pad e ∧ source I e=Bridge.decode I node.start ∧ target I e=Bridge.decode I node.finish ∧
      resource e=ProvenancePass.units one ∧ Bridge.sign neg (weight I e)=node.gain := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let cd := cast (congrArg Source r.canonical) d
  have h : (core cd t).pool.lookup key=some node := by
    dsimp only [runQuery] at found
    rw [run_core_cast r.canonical] at found
    exact found
  have leaf := core_origins cd t key node e h kind
  change (cast (congrArg Source r.canonical) d).pick _ _ _=_ at leaf
  rw [pick_cast r.canonical] at leaf
  exact selected_owner I b fit c pad neg _ _ _ e node.gain leaf

end Ohlc.WitnessIntegration

