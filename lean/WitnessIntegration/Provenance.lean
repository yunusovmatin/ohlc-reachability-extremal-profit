import WitnessIntegration.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessIntegration
open Tropical Weighted Efficient Witness Bit Storage Arena CanonicalArena
attribute [local irreducible] ProvenancePass.complete Preparation1A.readRanks StoredPreparation.ranks

/-- The exact read used for a leaf identifies a live node in the consumed chain. -/
theorem selected_owner (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) (one : Bool) (i j : Bridge.Index I) (e : Code) (w : Int) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    d.pick one (Fin.cast r.canonical.symm i) (Fin.cast r.canonical.symm j)=some (e,w) →
    ∃ trail p,
      ProvenancePass.Traversed r.state.heap (global_large I b) (CandidateArena.prepareStored I b fit c).state.ptr r.state.ptr trail ∧
      trail.map Prod.snd=CandidateArena.reference I c ∧ (p,e)∈trail ∧ p.val<r.state.heap.next ∧
      (ProvenancePass.leaf I b c r one i j).value=some (p,e,w) ∧
      Bridge.adjacency I c pad neg (ProvenancePass.units one) i j=.finite w ∧
      Bridge.Legal I c pad e ∧ source I e=Bridge.decode I i ∧ target I e=Bridge.decode I j ∧
      resource e=ProvenancePass.units one ∧ Bridge.sign neg (weight I e)=w := by
  let r := ProvenancePass.complete I b fit c pad neg
  dsimp only
  intro selected
  have h : (ProvenancePass.leaf I b c r one i j).value.map (fun (_,z,g) => (z,g))=some (e,w) := by
    simpa only [sourceOf,Fin.cast_cast,Fin.cast_refl] using selected
  dsimp only [r] at h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,trail,P,walk,order,own,valid,scores,leaves⟩ :=
    ProvenancePass.full_provenance_root I b fit c pad neg
  have leaf := (leaves one i j).2
  cases score : Bridge.adjacency I c pad neg (ProvenancePass.units one) i j with
  | infinity =>
    rw [score] at leaf
    simp only [leaf,Option.map_none,reduceCtorEq] at h
  | finite gain =>
    rw [score] at leaf
    obtain ⟨p,z,found,live,mem,legal,src,dst,res,score⟩ := leaf
    simp only [found,Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    obtain ⟨rfl,rfl⟩ := h
    exact ⟨trail,p,walk,order,mem,live,found,rfl,legal,src,dst,res,score⟩

theorem frontend_cost (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let s := r.state
    let ranks := StoredPreparation.ranks I b fit s.heap s.header s.head (complete_room I b fit c pad neg)
    r.bitOperations+2*r.size*r.size*(48*fee (globalWidth I b))+ranks.bitOperations+
      (Preparation1A.readRanks ranks.heap ranks.value r.size (rank_space_for_dim r.dimension)).bitOperations+
      (getIndices s.heap (global_large I b) s.header).bitOperations≤
      52000000000000000*(N I+1)^5*(combinedWidth I b)^2 := by
  let r := ProvenancePass.complete I b fit c pad neg
  let s := r.state
  let ranks := StoredPreparation.ranks I b fit s.heap s.header s.head (complete_room I b fit c pad neg)
  let A := N I+1
  let L := combinedWidth I b
  have base := ProvenancePass.complete_cost I b fit c pad neg
  change r.bitOperations+2*r.size*r.size*(48*Storage.fee (globalWidth I b))≤_ at base
  have labels := StoredPreparation.ranks_cost I b fit s.heap s.header s.head (complete_room I b fit c pad neg)
  change ranks.bitOperations≤_ at labels
  have read := Preparation1A.read_ranks_bound I b ranks.heap ranks.value r.size (rank_space_for_dim r.dimension)
  have size : r.size≤32*A^2 := by rw [r.canonical]; exact CanonicalArena.canonical_size I
  have pos : 0<A := by dsimp [A]; omega
  have one2 : 1≤A^2 := Nat.one_le_pow _ _ pos
  have one5 : 1≤A^5 := Nat.one_le_pow _ _ pos
  have read2 : 30000000*(r.size+1)≤990000000*A^2 := by omega
  have rr := Nat.le_trans read (Nat.mul_le_mul_right (L^2) read2)
  have up (k i : Nat) (h : i≤5) : k*A^i*L^2≤k*A^5*L^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left k (Nat.pow_le_pow_right pos h))
  have r5 := Nat.le_trans rr (up 990000000 2 (by decide))
  have l5 := Nat.le_trans labels (up 600000000000 4 (by decide))
  have hh := get_indices_cost s.heap (global_large I b) s.header
  have fee := global_fee_linear I b
  have last := Nat.mul_le_mul_right (L^2) (Nat.mul_le_mul_left 384000000 one5)
  change r.bitOperations+2*r.size*r.size*(48*Storage.fee (globalWidth I b))+ranks.bitOperations+
    (Preparation1A.readRanks ranks.heap ranks.value r.size (rank_space_for_dim r.dimension)).bitOperations+
    (getIndices s.heap (global_large I b) s.header).bitOperations≤52000000000000000*A^5*L^2
  rw [hh]
  dsimp only [A,L] at *
  simp only [Nat.mul_assoc,Nat.mul_one] at *
  omega
end Ohlc.WitnessIntegration

