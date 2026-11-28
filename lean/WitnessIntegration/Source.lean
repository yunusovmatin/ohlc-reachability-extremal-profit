import WitnessIntegration.Core
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 450000
namespace Ohlc.WitnessIntegration
open Tropical Weighted Efficient Witness Bit Storage CanonicalArena Arena
attribute [local irreducible] ProvenancePass.complete Bridge.vertices StoredPreparation.ranks Preparation1A.readRanks

theorem rank_space_for_dim {q n : Nat} (dim : Dimension q n) : n+2<2^q := by
  unfold Dimension at dim
  omega

def checkedIndex (n x : Nat) : Option (Fin n) :=
  if h : x<n then some ⟨x,h⟩ else none

theorem checked_index_value {n : Nat} (x : Nat) (i : Fin n) (eq : x=i.val) :
    checkedIndex n x=some i := by
  unfold checkedIndex
  rw [eq,dif_pos i.isLt]

def sourceOf (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2<2^(globalWidth I b)) : Source r.size :=
  let s := r.state
  let rs := StoredPreparation.ranks I b fit s.heap s.header s.head room
  let labels := Preparation1A.readRanks rs.heap rs.value r.size (rank_space_for_dim r.dimension)
  let header := (getIndices s.heap (global_large I b) s.header).value
  ⟨r.tables.1.zero,r.tables.1.one,labels.value,
    fun one i j => (ProvenancePass.leaf I b c r one (Fin.cast r.canonical i) (Fin.cast r.canonical j)).value.map
      (fun (_,e,w) => (e,w)),checkedIndex r.size header.start.val,checkedIndex r.size (StoredPreparation.finishIndex header c.terminal).val⟩

theorem complete_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (ProvenancePass.complete I b fit c pad neg).state.heap.next+2<2^(globalWidth I b) := by
  have h : (ProvenancePass.complete I b fit c pad neg).state.heap.next≤9008*(N I+1)^3 :=
    (ProvenancePass.full_provenance_root I b fit c pad neg).2.2.2.2.2.2.1
  have cap := global_cubic_capacity I b
  have pos : 1≤(N I+1)^3 := Nat.one_le_pow _ _ (by omega)
  omega

theorem source_header (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    (getIndices r.state.heap (global_large I b) r.state.header).value=
      (CandidateArena.prepareStored I b fit c).packet := by
  let p := CandidateArena.prepareStored I b fit c
  let r := ProvenancePass.complete I b fit c pad neg
  obtain ⟨_,_,_,head,ext,_⟩ := ProvenancePass.full_provenance_root I b fit c pad neg
  have rep := Integration.index_node_extension ext (global_large I b) p.indexRef p.packet p.index_rep
  rw [←head] at rep
  exact get_indices_value r.state.heap (global_large I b) r.state.header p.packet rep

theorem source_header_fields (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let h := (getIndices r.state.heap (global_large I b) r.state.header).value
    h.start.val=(Bridge.sourceIndex I).val ∧
      (StoredPreparation.finishIndex h c.terminal).val=(Bridge.terminalIndex I c).val := by
  dsimp only
  rw [source_header]
  constructor
  · exact CandidateArena.prepared_indices_exact I b fit c 0
  · rw [StoredPreparation.finish_stored_index]
    simpa only [wanted_terminal] using
      CandidateArena.prepared_indices_exact I b fit c (terminalSlot c.terminal)

theorem source_of_correct (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2<2^(globalWidth I b))
    (scores : ∀ one i j,
      ProvenancePass.cell r.tables.1 one (Fin.cast r.canonical.symm i) (Fin.cast r.canonical.symm j)=
        Bridge.adjacency I c pad neg (ProvenancePass.units one) i j)
    (leaves : ∀ one i j,
      match Bridge.adjacency I c pad neg (ProvenancePass.units one) i j with
      | .infinity => (ProvenancePass.leaf I b c r one i j).value=none
      | .finite gain => ∃ p e, (ProvenancePass.leaf I b c r one i j).value=some (p,e,gain) ∧
        Bridge.Legal I c pad e ∧ source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
        resource e=ProvenancePass.units one ∧ Bridge.sign neg (Weighted.weight I e)=gain)
    (ends : let h := (getIndices r.state.heap (global_large I b) r.state.header).value
      h.start.val=(Bridge.sourceIndex I).val ∧
        (StoredPreparation.finishIndex h c.terminal).val=(Bridge.terminalIndex I c).val) :
    Correct I c pad neg (cast (congrArg Source r.canonical) (sourceOf I b fit c r room)) := by
  cases r with
  | mk n dim eq s tables cost =>
    subst n
    change Correct I c pad neg (sourceOf I b fit c ⟨_,dim,rfl,s,tables,cost⟩ room)
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · apply Vector.ext; intro i hi
      apply Vector.ext; intro j hj
      let a : Bridge.Index I := ⟨i,hi⟩
      let b : Bridge.Index I := ⟨j,hj⟩
      change ProvenancePass.cell tables.1 false a b=entries (zeroA I c pad neg) a b
      rw [zeroA,entries_tabulate]
      exact scores false a b
    · apply Vector.ext; intro i hi
      apply Vector.ext; intro j hj
      let a : Bridge.Index I := ⟨i,hi⟩
      let b : Bridge.Index I := ⟨j,hj⟩
      change ProvenancePass.cell tables.1 true a b=entries (tabulate (Bridge.adjacency I c pad neg 1)) a b
      rw [entries_tabulate]
      exact scores true a b
    · funext i
      let rs := StoredPreparation.ranks I b fit s.heap s.header s.head room
      let C := (Preparation.buildCache I).value
      have h := Preparation1A.packed_read_exact I b C (Bridge.vertices I) rfl rs.heap rs.value
        (StoredPreparation.ranks_rep I b fit s.heap s.header s.head room)
      have simplify (len : Nat) (e : len=(Bridge.vertices I).length) (sp : len+2<2^(globalWidth I b)) :
          ((Preparation1A.readRanks rs.heap rs.value len sp).value.cast e)=
            (Preparation1A.readRanks rs.heap rs.value (Bridge.vertices I).length (rank_space_for_dim dim)).value := by
        subst len
        rfl
      rw [simplify,Arithmetic.ranks_work_value] at h
      dsimp only [sourceOf]
      rw [h,Preparation.ranks_agree,Scatter.rank_value]
      rfl
    · intro one i j
      have leaf := leaves one i j
      change pickWeight ((ProvenancePass.leaf I b c ⟨_,dim,rfl,s,tables,cost⟩ one i j).value.map _)=_
      cases a : Bridge.adjacency I c pad neg (ProvenancePass.units one) i j with
      | infinity => rw [a] at leaf; simp only [leaf,Option.map_none,pickWeight]
      | finite gain =>
        rw [a] at leaf
        obtain ⟨p,e,found,_⟩ := leaf
        simp only [found,Option.map_some,pickWeight]
    · intro one i j e w chosen
      have leaf := leaves one i j
      change (ProvenancePass.leaf I b c ⟨_,dim,rfl,s,tables,cost⟩ one i j).value.map _=some (e,w) at chosen
      cases a : Bridge.adjacency I c pad neg (ProvenancePass.units one) i j with
      | infinity => rw [a] at leaf; simp only [leaf,Option.map_none,reduceCtorEq] at chosen
      | finite gain =>
        rw [a] at leaf
        obtain ⟨p,z,found,legal,src,dst,res,score⟩ := leaf
        simp only [found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at chosen
        obtain ⟨rfl,rfl⟩ := chosen
        exact ⟨Bridge.legal_finite I c pad z legal,legal,src,dst,res,score.symm⟩
    · dsimp only [sourceOf]
      exact checked_index_value _ _ ends.1
    · dsimp only [sourceOf]
      exact checked_index_value _ _ ends.2

theorem complete_source_correct (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    Correct I c pad neg (cast (congrArg Source r.canonical) d) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,trail,P,walk,order,own,valid,scores,leaves⟩ :=
    ProvenancePass.full_provenance_root I b fit c pad neg
  refine source_of_correct I b fit c pad neg _ _ (fun one i j => (scores one i j).1) ?_
    (source_header_fields I b fit c pad neg)
  intro one i j
  have leaf := (leaves one i j).2
  cases a : Bridge.adjacency I c pad neg (ProvenancePass.units one) i j with
  | infinity => simpa only [a] using leaf
  | finite gain =>
    rw [a] at leaf
    obtain ⟨p,e,found,live,mem,legal,src,dst,res,score⟩ := leaf
    exact ⟨p,e,found,legal,src,dst,res,score⟩
end Ohlc.WitnessIntegration

