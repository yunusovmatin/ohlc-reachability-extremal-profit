import Preparation1A.RankStore

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
namespace Ohlc
namespace Preparation1A
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena

theorem packed_read_exact (I : Instance) (b : Nat) (C : Cache I) (vs : List Vertex)
    (agree : vs=Bridge.vertices I) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b))
    (rep : RankRep H ptr (rankListBits I b C vs).value (rank_space I b C vs agree) 4) :
    ((readRanks H ptr (rankListBits I b C vs).value.length (rank_space I b C vs agree)).value.cast
      (rank_list_length I b C vs))=(ranksWork I C vs).value := by
  rw [read_ranks_value,packed_ranks_value H ptr vs (rankListBits I b C vs).value
    (rank_list_length I b C vs) (rank_space I b C vs agree) rep]
  simp only [Vector.cast_cast,Vector.cast_rfl]
  exact packed_rank_list_value I b C vs

theorem pack_matrix_pair {q n : Nat} (H J : Heap q) (ext : Extension H J)
    (p : Storage.Matrices q) (dim : Dimension q n) (D : Scatter.Matrices n)
    (rep : PairRep H p dim D) : PairRep J p dim D :=
  ⟨matrix_rep_extension ext _ dim _ rep.zero,matrix_rep_extension ext _ dim _ rep.one⟩

structure Accounted (I : Instance) (b : Nat) (c : Component) where
  value : PreparedQuery I c
  bitOperations : Nat
  heap : Heap (globalWidth I b)
  matrixRefs : Storage.Matrices (globalWidth I b)
  rankPointer : Word (globalWidth I b)

/-- Concrete hybrid preparation assembly: the preserved stored loop performs
    all edge checks and persistent matrix copies; stored rank packing and
    charged readout follow. Typed front/buffer realisation remains a separate
    obligation, not a premise of the value/counter statements. -/
def assemble (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) : Accounted I b c :=
  let vs:=front.vertices
  let dim:=global_dimension I b vs.length (Loop.supplied_vertices_size I vs front.agrees)
  let loop:=Loop.execute I b fit C c pad neg vs front.agrees
  let labels:=ranks I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  let zero:=readMatrix labels.heap loop.1.refs.zero dim
  let one:=readMatrix labels.heap loop.1.refs.one dim
  let native:=readRanks labels.heap labels.value (rankListBits I b C vs).value.length
    (rank_space I b C vs front.agrees)
  let value : PreparedQuery I c:=⟨vs,front.agrees,⟨zero.value,one.value⟩,
    native.value.cast (rank_list_length I b C vs),front.start,front.finish⟩
  ⟨value,loop.2+labels.bitOperations+zero.bitOperations+one.bitOperations+native.bitOperations+
    32*fee (globalWidth I b),labels.heap,loop.1.refs,labels.value⟩

def expected (I : Instance) (C : Cache I) (c : Component) (pad neg : Bool)
    (front : IndexedFront I c) : PreparedQuery I c :=
  ⟨front.vertices,front.agrees,
    (prepareWork I C c pad neg front.vertices front.agrees).value,
    (ranksWork I C front.vertices).value,front.start,front.finish⟩

theorem assembly_value (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    (assemble I b fit C c pad neg front).value=expected I C c pad neg front := by
  let vs:=front.vertices
  let dim:=global_dimension I b vs.length (Loop.supplied_vertices_size I vs front.agrees)
  let loop:=Loop.execute I b fit C c pad neg vs front.agrees
  let stored:=ranks I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have ext:=ranks_extension I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have rep:=pack_matrix_pair loop.1.heap stored.heap ext loop.1.refs dim _
    (Loop.execute_matrix_rep I b fit C c pad neg vs front.agrees)
  have zero:=read_matrix_value stored.heap loop.1.refs.zero dim _ rep.zero
  have one:=read_matrix_value stored.heap loop.1.refs.one dim _ rep.one
  have labs:=packed_read_exact I b C vs front.agrees stored.heap stored.value
    (ranks_rep I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees))
  change (⟨vs,front.agrees,⟨_,_⟩,_,front.start,front.finish⟩ : PreparedQuery I c)=_
  rw [zero,one,labs,scatter_preparation_value]
  rfl

theorem assembly_stored_matrices (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    PairRep (assemble I b fit C c pad neg front).heap
      (assemble I b fit C c pad neg front).matrixRefs
      (global_dimension I b front.vertices.length (Loop.supplied_vertices_size I _ front.agrees))
      (prepareWork I C c pad neg front.vertices front.agrees).value := by
  let vs:=front.vertices
  let loop:=Loop.execute I b fit C c pad neg vs front.agrees
  have ext:=ranks_extension I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have rep:=pack_matrix_pair _ _ ext _ _ _ (Loop.execute_matrix_rep I b fit C c pad neg vs front.agrees)
  rw [scatter_preparation_value] at rep
  exact rep

theorem assembly_stored_ranks (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    RankRep (assemble I b fit C c pad neg front).heap (assemble I b fit C c pad neg front).rankPointer
      (rankListBits I b C front.vertices).value (rank_space I b C front.vertices front.agrees) 4 :=
  ranks_rep I b fit C front.vertices front.agrees
    (Loop.execute I b fit C c pad neg front.vertices front.agrees).1.heap
    (loop_rank_room I b fit C c pad neg front.vertices front.agrees)

theorem assembly_capacity (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    (assemble I b fit C c pad neg front).heap.next<2^(globalWidth I b) := by
  let vs:=front.vertices
  have next:=ranks_next I b fit C vs front.agrees
    (Loop.execute I b fit C c pad neg vs front.agrees).1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have room:=loop_rank_room I b fit C c pad neg vs front.agrees
  change (ranks I b fit C vs front.agrees
    (Loop.execute I b fit C c pad neg vs front.agrees).1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)).heap.next<_
  rw [next]
  exact room

theorem assembly_words (I : Instance) (b : Nat) (fit : InputFits I b) (C : Cache I)
    (c : Component) (pad neg : Bool) (front : IndexedFront I c) :
    (assemble I b fit C c pad neg front).heap.allocatedWords≤168000*(N I+1)^5 := by
  let vs:=front.vertices
  let loop:=Loop.execute I b fit C c pad neg vs front.agrees
  have words:=ranks_words I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)
  have bound : loop.1.heap.allocatedWords≤167000*(N I+1)^5:=Loop.execute_allocation_bound I b fit C c pad neg vs front.agrees
  have size:=Loop.supplied_vertices_size I vs front.agrees
  have raised:=raise_degree (show 0<N I+1 by omega) 64 2 5 (by decide)
  have positive : 1≤(N I+1)^5:=Nat.one_le_pow _ _ (by omega)
  change (ranks I b fit C vs front.agrees loop.1.heap (loop_rank_room I b fit C c pad neg vs front.agrees)).heap.allocatedWords≤_
  rw [words]
  omega

end Preparation1A
end Ohlc
