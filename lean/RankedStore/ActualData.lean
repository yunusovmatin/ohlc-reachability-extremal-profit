import RankedStore.Closure

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
namespace Ohlc
namespace RankedStore
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena CanonicalArena MatrixStore StoredPreparation

theorem loaded_matrices (I : Instance) (b : Nat) (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b))
    (c : Component) (neg : Bool) (ready : Prepared I b H ref c neg) :
    PairRep H ⟨(loadPrepared H ref (record_space I b)).value.zero,(loadPrepared H ref (record_space I b)).value.one⟩
      (queryDimension I b c (preparedView I c neg)) (preparedView I c neg).matrices := by
  obtain ⟨f,node,vs,count,mat,rest⟩:=prepared_canonical I b H ref c neg ready
  rw [load_prepared_exact H ref (record_space I b) f node]
  exact mat

theorem prepared_zero_bounded (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    MatrixBound (3*2^b) (preparedView I c neg).matrices.zero := by
  have bound:=(actual_query_adjacencies I b fit (buildCache I).value c neg).1
  rw [←prepared_view_exact I c neg] at bound
  exact bound

theorem loaded_zero_canonical (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg) :
    MatrixValid H (loadPrepared H ref (record_space I b)).value.zero
      (global_dimension I b (Bridge.vertices I).length (canonical_size I)) (3*2^b) :=
  ⟨(preparedView I c neg).matrices.zero,(loaded_matrices I b H ref c neg ready).zero,prepared_zero_bounded I b fit c neg⟩

theorem matrix_valid_dimension_congr {q M : Nat} (H : Heap q) (ref : Word q) (n m : Nat) (eq : n=m)
    (dn : Dimension q n) (dm : Dimension q m) (valid : MatrixValid H ref dn M) : MatrixValid H ref dm M := by
  subst m;exact valid

def loadedZeroValid (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b)) (ref : Word (globalWidth I b)) (c : Component) (neg : Bool)
    (ready : Prepared I b H ref c neg) :
    MatrixValid H (loadPrepared H ref (record_space I b)).value.zero (loadedDimension I b H ref c neg ready) (3*2^b) :=
  matrix_valid_dimension_congr H (loadPrepared H ref (record_space I b)).value.zero _ _
    (loaded_count I b H ref c neg ready).symm (global_dimension I b (Bridge.vertices I).length (canonical_size I))
    (loadedDimension I b H ref c neg ready) (loaded_zero_canonical I b fit H ref c neg ready)

theorem closure_data_margin (I : Instance) (b : Nat) (c : Component) (neg : Bool) :
    ((Bridge.vertices I).length+1)*(3*2^b)<2^(globalWidth I b) := by
  let n:=(Bridge.vertices I).length
  let M:=3*2^b
  let E:=(I.params.K+1)*(n*M+M+n*M)
  have data:=NumericalBit.query_data I b c (preparedView I c neg)
  change natWidth (2*E)+2≤globalWidth I b at data
  have step:=Nat.mul_le_mul_right (n*M+M+n*M) (show 1≤I.params.K+1 by omega)
  simp only [Nat.one_mul] at step
  have small : (n+1)*M≤2*E:=by
    dsimp only [E]
    simp only [Nat.add_mul,Nat.one_mul]
    omega
  have mag:=nat_magnitude (2*E)
  have grow:=Nat.pow_le_pow_right (by decide : 0<2) (show natWidth (2*E)≤globalWidth I b by omega)
  exact Nat.lt_of_le_of_lt small (Nat.lt_of_lt_of_le mag grow)

theorem closure_nodes_polynomial (n : Nat) : closureNodes n=3*n^2+5*n+1 := by
  dsimp only [closureNodes,fillStride]
  grind

theorem closure_footprint_polynomial (n : Nat) : closureFootprint n=2*n^3+15*n^2+15*n+2 := by
  dsimp only [closureFootprint,fillFootprint]
  grind

theorem actual_closure_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (neg : Bool) :
    (StoredPreparation.prepare I b fit c true neg).heap.next+closureNodes (Bridge.vertices I).length<2^(globalWidth I b) := by
  have old:=prepare_next I b fit c true neg
  have size:=canonical_size I
  have squared:=Nat.pow_le_pow_left size 2
  have eq : (32*(N I+1)^2)^2=1024*(N I+1)^4:=by rw [Nat.mul_pow,←Nat.pow_mul]
  rw [eq] at squared
  have rise:=raise_degree (show 0<N I+1 by omega) 6300 3 4 (by decide)
  have rise2:=raise_degree (show 0<N I+1 by omega) 32 2 4 (by decide)
  have one : 1≤(N I+1)^4:=Nat.one_le_pow _ _ (by omega)
  have cap:=quartic_capacity I b
  rw [closure_nodes_polynomial]
  omega

theorem closure_dimension_congr {q : Nat} (H : Heap q) (large : 12<2^q) (a labels : Word q) (M : Nat)
    (n m : Nat) (eq : n=m) (dn : Dimension q n) (dm : Dimension q m)
    (an : MatrixValid H a dn M) (am : MatrixValid H a dm M)
    (rn : H.next+closureNodes n<2^q) (rm : H.next+closureNodes m<2^q)
    (bn : (n+1)*M<2^q) (bm : (m+1)*M<2^q) :
    (closureCore H large dn a labels M an rn bn).result=(closureCore H large dm a labels M am rm bm).result := by
  subst m;rfl

end RankedStore
end Ohlc
