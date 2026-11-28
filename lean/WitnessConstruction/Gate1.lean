import WitnessConstruction.Exact
import WitnessConstruction.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration
attribute [local irreducible] ProvenancePass.complete Bridge.vertices StoredPreparation.ranks fromResult

theorem matrix_cast_exact (I : Instance) (b : Nat) (c : Component) (r : ProvenancePass.Result I b c)
    (D : Scatter.Matrices (Bridge.vertices I).length)
    (atCell : ∀ one i j,
      ProvenancePass.cell r.tables.1 one (Fin.cast r.canonical.symm i) (Fin.cast r.canonical.symm j)=
        ProvenancePass.cell D one i j) :
    r.tables.1=cast (congrArg Scatter.Matrices r.canonical.symm) D := by
  cases r with
  | mk n dim eq s tables cost =>
    subst n
    have hz : tables.1.zero=D.zero := by
      apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      exact atCell false ⟨i,hi⟩ ⟨j,hj⟩
    have hu : tables.1.one=D.one := by
      apply Vector.ext
      intro i hi
      apply Vector.ext
      intro j hj
      exact atCell true ⟨i,hi⟩ ⟨j,hj⟩
    change tables.1=D
    revert hz hu
    cases tables.1
    cases D
    simp only [Scatter.Matrices.mk.injEq]
    exact fun hz hu => ⟨hz,hu⟩

/-- The actual original-input executable prefix, with represented outputs and
    costs for every allocated word, copied row link and shared Code pointer. -/
theorem boundary_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let out := execute I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    Realises I b r.dimension d out.heap out.value ∧
    Extension r.state.heap out.heap ∧ out.heap.next<2^(globalWidth I b) ∧
    out.heap.allocatedWords≤313000*(N I+1)^5 ∧ out.heap.allocatedWords<2^(globalWidth I b) ∧
    out.bitOperations≤52000000000000000*(N I+1)^5*(combinedWidth I b)^2 ∧
    (∀addr : Address (globalWidth I b),
      decodeAddress (globalWidth I b) (encodeAddress addr).1 (encodeAddress addr).2=some addr ∧
        natWidth (encodeAddress addr).1+natWidth (encodeAddress addr).2≤160*combinedWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let D := ProvenancePass.scores I b c pad neg
  have h := ProvenancePass.full_provenance_root I b fit c pad neg
  obtain ⟨num,_,_,_,_,_,_,_,_,_,_,_,trail,P,walk,order,own,owned,score,leaves⟩ := h
  have mat := matrix_cast_exact I b c r D (fun one i j =>
    (score one i j).1.trans (ProvenancePass.score_adjacency I b c pad neg one i j).symm)
  have exactView := from_result_exact I b fit c pad neg r (boundary_room I b fit c pad neg) D P num own trail owned mat
  obtain ⟨ext,next,words,wordRoom,cost⟩ := execute_bounds I b fit c pad neg
  exact ⟨exactView,ext,next,words,wordRoom,cost,fun addr =>
    ⟨decode_encode_address addr,Nat.le_trans (address_width (global_width_positive I b) addr)
      (by have z := global_width_linear I b; omega)⟩⟩

end Ohlc.WitnessConstruction

