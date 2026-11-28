import Ohlc.GraphRankBits

set_option autoImplicit false
namespace Ohlc
namespace GraphBit
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit

/-- Value-only packing boundary: no array-materialisation bit cost claimed. -/
def rankVectorValue (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) : Vector Nat vs.length :=
  ⟨(rankListBits I b C vs).value.toArray,by simp only [List.size_toArray,rank_list_length]⟩

theorem rank_vector_value (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    rankVectorValue I b C vs=(ranksWork I C vs).value := by
  apply Vector.ext
  intro i hi
  simp [rankVectorValue,rank_list_value,ranks_work_value,Preparation.ranks]

def packRanks (vs : List Vertex) (labels : List Nat) (length : labels.length=vs.length) : Vector Nat vs.length :=
  ⟨labels.toArray,by simp only [List.size_toArray,length]⟩

theorem packed_rank_list_value (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex) :
    packRanks vs (rankListBits I b C vs).value (rank_list_length I b C vs)=(ranksWork I C vs).value :=
  rank_vector_value I b C vs

/-- NOT a complete preparation bit measure. Matrix/storage/packing charges are
    intentionally absent, and prefixCharge must not be used as total cost. -/
structure QueryPrefix (I : Instance) (c : Component) where
  value : PreparedQuery I c
  prefixCharge : Nat

def queryPrefix (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool) : QueryPrefix I c :=
  let vs := indexedVertices I b C
  let agree := indexed_vertices_agree I b C
  let matrices := scatterPreparation I b C c pad neg vs.value agree
  let labels := rankListBits I b C vs.value
  let packed := packRanks vs.value labels.value (rank_list_length I b C vs.value)
  let start := lookupBits I b vs.value sourceVertex (by rw [agree]; exact (Bridge.vertex_mem I _).mpr (source_valid I))
  let finish := lookupBits I b vs.value (.terminal c.terminal) (by rw [agree]; exact (Bridge.vertex_mem I _).mpr trivial)
  ⟨⟨vs.value,agree,matrices.value,packed,start.value,finish.value⟩,
    vs.bitOperations+matrices.prefixCharge+labels.bitOperations+start.bitOperations+finish.bitOperations⟩

def queryValue (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs : List Vertex) (agree : vs=Bridge.vertices I) : PreparedQuery I c :=
  ⟨vs,agree,(prepareWork I C c pad neg vs agree).value,(ranksWork I C vs).value,
    (lookupWork vs sourceVertex (by rw [agree]; exact (Bridge.vertex_mem I _).mpr (source_valid I))).value,
    (lookupWork vs (.terminal c.terminal) (by rw [agree]; exact (Bridge.vertex_mem I _).mpr trivial)).value⟩

theorem query_value_congr (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (vs ws : List Vertex) (hv : vs=Bridge.vertices I) (hw : ws=Bridge.vertices I) (eq : vs=ws) :
    queryValue I C c pad neg vs hv=queryValue I C c pad neg ws hw := by
  cases eq
  rfl

theorem query_prefix_value (I : Instance) (b : Nat) (C : Cache I) (c : Component) (pad neg : Bool) :
    (queryPrefix I b C c pad neg).value=(queryPreparation I C c pad neg).value := by
  simp only [queryPrefix,queryPreparation,scatter_preparation_value,packed_rank_list_value,lookup_bits_value]
  change queryValue I C c pad neg (indexedVertices I b C).value (indexed_vertices_agree I b C)=
    queryValue I C c pad neg (verticesWork I C).value (vertices_work_agree I C)
  exact query_value_congr I C c pad neg _ _ _ _ (indexed_vertices_value I b C)

def cachedQueryPrefix (I : Instance) (b : Nat) (c : Component) (pad neg : Bool) : QueryPrefix I c :=
  let C := cacheBits I
  let q := queryPrefix I b C.value c pad neg
  ⟨q.value,C.bitOperations+q.prefixCharge⟩

theorem cached_query_prefix_value (I : Instance) (b : Nat) (c : Component) (pad neg : Bool) :
    (cachedQueryPrefix I b c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value := by
  simp only [cachedQueryPrefix,query_prefix_value,cache_bits_value]

/-- Checked partial root: exact graph value and complete vertex-stage counter.
    There is deliberately no total preparation-cost conjunct. -/
theorem preparation_prefix_root (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    (cachedQueryPrefix I b c pad neg).value=(queryPreparation I (buildCache I).value c pad neg).value ∧
    (indexedVertices I b (buildCache I).value).bitOperations≤
      20000000000*(N I+1)^4*(combinedWidth I b)^2 ∧
    (∀x∈(indexedVertices I b (buildCache I).value).value,VertexBound (N I) (2^b) x) :=
  ⟨cached_query_prefix_value I b c pad neg,indexed_vertices_polynomial I b fit _,indexed_vertex_bound I b fit _⟩

end GraphBit
end Ohlc
