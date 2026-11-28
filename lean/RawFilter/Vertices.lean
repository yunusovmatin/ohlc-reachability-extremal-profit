import RawFilter.Contracts
import ChargedProducer.Tape
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RawFilter
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena ChargedProducer

def prepareObserved (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (w : Nat)
    (same : w=globalWidth I b) : CandidateArena.StoredPrepared I b fit c :=
  let ar := canonicalFromVertices I b fit (verticesAt I b fit w same) (vertices_at_exact I b fit w same)
  let eq := canonical_from_vertices_exact I b fit _ (vertices_at_exact I b fit w same)
  let p := getIndices ar.heap (global_large I b) ar.value.1
  fromHeaderAt I b fit w same c ar eq p rfl

theorem prepare_observed_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (w : Nat)
    (same : w=globalWidth I b) :
    prepareObserved I b fit c w same=CandidateArena.prepareStored I b fit c := by
  have e := canonical_from_vertices_exact I b fit _ (vertices_at_exact I b fit w same)
  unfold prepareObserved CandidateArena.prepareStored
  simp only [from_header_at_exact,e]

end Ohlc.RawFilter




