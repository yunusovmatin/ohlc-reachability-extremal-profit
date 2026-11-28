import WitnessFinish.Query
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessFinish
open Storage Bit Weighted Tropical Witness WitnessSchedule MatrixStore WitnessConstruction WitnessIntegration Arena
attribute [local irreducible] ProvenancePass.complete WitnessIntegration.sourceOf runBudget executeZero

structure ZeroEdges {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (s : Witness.State n) : Prop where
  boundary : x.zero.boundary.val<H.next
  value : ∀ i j : Fin n, (readZeroEdge H large sp x.zero.boundary dim i j).value=s.pool.zero.lookup (edgeKey i j)

theorem actual_zero_edges (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let x := runBudget I b fit c pad neg
    ZeroEdges x.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension x.value (core d (budget I.params c)) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let x := runBudget I b fit c pad neg
  let z := executeZero I b fit c pad neg
  let sp := StoredPreparation.record_space I b
  have root := original_query_root I b fit c pad neg
  have pre := zero_boundary_root I b fit c pad neg
  have live : z.value.boundary.val<z.heap.next := by
    rw [pre.1]
    exact Nat.lt_of_lt_of_le (boundary_live I b fit c pad neg) pre.2.2.1.next
  have rep := realises_frame I b r.dimension d z.value.boundary root.2.1 live (stored_zero_tables I b fit c pad neg).1
  refine ⟨?_,?_⟩
  · rw [root.1]
    exact Nat.lt_of_lt_of_le live root.2.1.next
  · intro i j
    rw [root.1,core_zero_table]
    exact rep.edges i j

/-- Resolution of a node from its original key, using the actual heap.
    This predicate records the represented cell and its unchanged child keys. -/
def StoredNode {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (key : Ref n) (node : Witness.Node n (Ref n)) : Prop :=
  match key with
  | .inl z =>
    if z.isPath then
      x.zero.paths.val<H.next ∧
      ((readPath H x.zero.paths x.zero.closure dim z.start z.finish).value.map (Witness.Node.mapRefs Sum.inl))=some node
    else
      x.zero.boundary.val<H.next ∧
      ((readZeroEdge H large sp x.zero.boundary dim z.start z.finish).value.map (Witness.Node.mapRefs Sum.inl))=some node
  | .inr (k,i,j) =>
    ∃ (word ptr : Word q) (f : StoredPreparation.Fields q), word.val=k ∧ (locate H sp word x.current.dir.length.val x.current.dir.head).value=some ptr ∧
      StoredPreparation.Node H ptr sp f ∧ f.labels=word ∧ (readLayer H large sp ptr dim i j).value=some node

theorem stored_node_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (x : QueryHandles q) (d : Source n) (t : Nat)
    (ready : Ready H sp dim x d t) (edges : ZeroEdges H large sp dim x (core d t))
    (dir : DirRep H large sp dim x.current.dir (core d t).pool)
    (key : Ref n) (node : Witness.Node n (Ref n)) (found : (core d t).pool.lookup key=some node) :
    StoredNode H large sp dim x key node := by
  cases key with
  | inl key =>
    rcases key with ⟨p,i,j⟩
    cases p
    · refine ⟨edges.boundary,?_⟩
      rw [edges.value i j]
      exact found
    · refine ⟨ready.pathLive,?_⟩
      rw [ready.path i j]
      exact found
  | inr key =>
    rcases key with ⟨k,i,j⟩
    have bound := lookup_stage_bound _ k i j node found
    let word : Word q := ⟨k,by rw [←dir.length] at bound; exact Nat.lt_trans bound x.current.dir.length.isLt⟩
    cases h : (core d t).pool.layers[k]? with
    | none => simp [Pool.lookup,h] at found
    | some L =>
      have h' : (core d t).pool.layers[word.val]?=some L := h
      obtain ⟨ptr,f,loc,nodeRep,label,layerRep⟩ := locate_exact dir.chain word L h'
      refine ⟨word,ptr,f,rfl,?_,nodeRep,label,?_⟩
      · rw [dir.length]
        exact loc
      · rw [layerRep (extension_refl H)]
        simpa only [Pool.lookup,h,Option.bind_some] using found

theorem original_nodes (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let x := runOne I b fit c pad neg
    ∀ key node,(core d (budget I.params c)).pool.lookup key=some node →
      StoredNode x.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension x.value.handles key node := by
  dsimp only
  intro key node h
  have a := actual_one_root I b fit c pad neg
  rw [a.heap,a.handles]
  exact stored_node_exact _ _ _ _ _ _ _ (actual_ready I b fit c pad neg) (actual_zero_edges I b fit c pad neg)
    (original_query_root I b fit c pad neg).2.2.2.1 key node h

end Ohlc.WitnessFinish
