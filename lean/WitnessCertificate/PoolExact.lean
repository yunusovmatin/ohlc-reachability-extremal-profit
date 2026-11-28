import WitnessCertificate.Collect
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessConstruction WitnessFinish WitnessIntegration MatrixStore
attribute [local irreducible] ProvenancePass.complete WitnessIntegration.sourceOf runBudget runOne

def poolImage {n : Nat} (p : Pool n) : List (Cell n) :=
  grid (fun i j => p.lookup (.inl (edgeKey i j))) ++
  grid (fun i j => p.lookup (.inl (pathKey i j))) ++
  p.layers.reverse.flatMap (fun L => grid (fun (i j : Fin n) => L[i][j]))

def ClosedRefs {n : Nat} (p : Pool n) : Prop :=
  ∀ k x,p.lookup k=some x → InstructionStages p.layers.length x.instruction

theorem lookup_stages {n : Nat} (p : Pool n) (k : Ref n) (node : Witness.Node n (Ref n))
    (found : p.lookup k=some node) : InStages p.layers.length k := by
  cases k with
  | inl _ => trivial
  | inr p' =>
    rcases p' with ⟨s,i,j⟩
    exact lookup_stage_bound p s i j node found

theorem closed_good (I : Instance) (c : Component) (pad neg : Bool)
    (p : Pool (Bridge.vertices I).length) (good : p.Good I c pad neg) :
    ClosedRefs p := by
  intro k node h
  have localGood := good k node h
  cases ei : node.instruction with
  | empty => trivial
  | edge _ => trivial
  | join a b =>
    simp only [Good,ei] at localGood
    cases ha : p.lookup a with
    | none => simp [ha] at localGood
    | some u =>
      cases hb : p.lookup b with
      | none => simp [ha,hb] at localGood
      | some v => exact ⟨lookup_stages p a u ha,lookup_stages p b v hb⟩

theorem closed_core_cast {n m : Nat} (eq : n=m) (d : Source n) (t : Nat)
    (h : ClosedRefs (core (cast (congrArg Source eq) d) t).pool) :
    ClosedRefs (core d t).pool := by subst m; exact h

theorem actual_closed (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) (t : Nat) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    ClosedRefs (core d t).pool := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  exact closed_core_cast r.canonical d t
    (closed_good I c pad neg _ (core_correct I c pad neg _ (complete_source_correct I b fit c pad neg) t).1)

theorem layer_member_closed {n : Nat} (p : Pool n) (closed : ClosedRefs p) (L : Layer n) (mem : L∈p.layers)
    (i j : Fin n) (x : Witness.Node n (Ref n)) (found : L[i][j]=some x) :
    InstructionStages p.layers.length x.instruction := by
  obtain ⟨k,lt,eq⟩ := List.getElem_of_mem mem
  have h : p.layers[k]?=some L := by rw [List.getElem?_eq_getElem lt,eq]
  apply closed (.inr (k,i,j)) x
  simpa only [Pool.lookup,h,Option.bind_some] using found

theorem collect_stages_exact {q n : Nat} {H : Heap q} {large : 12<2^q} {sp : 14<2^q}
    {dim : Dimension q n} {ptr : Word q} {ls : List (Layer n)}
    (chain : Chain H large sp dim ptr ls) (d : Nat)
    (closed : ∀ (L : Layer n),L∈ls → ∀ (i j : Fin n) x,L[i][j]=some x → InstructionStages d x.instruction) :
    decodeCells (widened_large large) n d (collectStages H large sp dim ls.length ptr)=
      some (ls.reverse.flatMap (fun L => grid (fun (i j : Fin n) => L[i][j]))) := by
  induction chain with
  | empty => rfl
  | @push p prev ls L f node back label cells old ih =>
    have r := ih (fun l m => closed l (List.mem_append_left _ m))
    have g : decodeCells (widened_large large) n d (grid (layerSlot H large sp p dim))=
        some (grid (fun (i j : Fin n) => L[i][j])) := by
      apply decode_grid
      intro i j
      have value := cells (extension_refl H) i j
      have proper (x : Witness.Node n (Ref n)) (h : (readLayer H large sp p dim i j).value=some x) :
          InstructionStages d x.instruction := closed L (by simp) i j x (value ▸ h)
      have exactCell := checked_pack_exact large dim _ (layer_width H large sp p dim i j) d proper
      change decodeSlot (widened_large large) n d (layerSlot H large sp p dim i j)=_ at exactCell
      rw [value] at exactCell
      exact exactCell
    rw [List.length_append,List.length_singleton,List.reverse_append,show ([L] : List (Layer n)).reverse=[L] by rfl,List.flatMap_append]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,collectStages]
    rw [load_prepared_exact H p sp f node,back]
    exact decode_cells_append _ _ _ _ _ _ _ g r

theorem collect_pool_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (x : QueryHandles q) (d : Source n) (t : Nat)
    (ready : Ready H sp dim x d t) (edges : ZeroEdges H large sp dim x (core d t))
    (dir : DirRep H large sp dim x.current.dir (core d t).pool)
    (closed : ClosedRefs (core d t).pool) :
    decodeCells (widened_large large) n x.current.dir.length.val (collectPool H large sp dim x)=
      some (poolImage (core d t).pool) := by
  let p := (core d t).pool
  have edge (i j : Fin n) :
      (readZeroEdge H large sp x.zero.boundary dim i j).value.map (Witness.Node.mapRefs Sum.inl)=
        p.lookup (.inl (edgeKey i j)) := by rw [edges.value]; rfl
  have path (i j : Fin n) :
      (readPath H x.zero.paths x.zero.closure dim i j).value.map (Witness.Node.mapRefs Sum.inl)=
        p.lookup (.inl (pathKey i j)) := by rw [ready.path]; rfl
  have e : decodeCells (widened_large large) n p.layers.length (grid (edgeSlot H large sp x.zero.boundary dim))=
      some (grid (fun i j => p.lookup (.inl (edgeKey i j)))) := by
    apply decode_grid
    intro i j
    have proper (v : Witness.Node n (Ref n)) (h : _=some v) :=
      closed (.inl (edgeKey i j)) v ((edge i j).symm.trans h)
    have eq := checked_pack_exact large dim _ (zero_edge_width H large sp x.zero.boundary dim i j) p.layers.length proper
    change decodeSlot (widened_large large) n p.layers.length (edgeSlot H large sp x.zero.boundary dim i j)=_ at eq
    rw [edge] at eq
    exact eq
  have z : decodeCells (widened_large large) n p.layers.length (grid (pathSlot H large x.zero.paths x.zero.closure dim))=
      some (grid (fun i j => p.lookup (.inl (pathKey i j)))) := by
    apply decode_grid
    intro i j
    have proper (v : Witness.Node n (Ref n)) (h : _=some v) :=
      closed (.inl (pathKey i j)) v ((path i j).symm.trans h)
    have eq := checked_pack_exact large dim _ (zero_path_width H x.zero.paths x.zero.closure dim i j) p.layers.length proper
    change decodeSlot (widened_large large) n p.layers.length (pathSlot H large x.zero.paths x.zero.closure dim i j)=_ at eq
    rw [path] at eq
    exact eq
  have stages := collect_stages_exact dir.chain p.layers.length (fun L h => layer_member_closed p closed L h)
  rw [collectPool,dir.length,poolImage]
  exact decode_cells_append _ _ _ _ _ _ _ (decode_cells_append _ _ _ _ _ _ _ e z) stages

end Ohlc.WitnessCertificate
