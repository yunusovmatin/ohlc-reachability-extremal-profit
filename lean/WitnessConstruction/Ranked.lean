import WitnessConstruction.Gate1
import RankedStore.ExecRoot
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration RankedStore
attribute [local irreducible] ProvenancePass.complete fromResult execute MatrixStore.loadPrepared
attribute [local irreducible] RankedStore.closureExec RankedStore.closureCore

theorem close_core {q n : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (a labels : Word q) (room : H.next+closureNodes n<2^q) (A : Dense n)
    (mat : MatrixRep H a dim A) (ls : Vector Nat n) (span : ls.toList.length+2<2^q)
    (rank : RankRep H labels ls.toList span 4) (M : Nat)
    (ab : MatrixBound M A) (data : (n+1)*M<2^q)
    (safe : ClosureSafe H a dim) :
    let out := closureExec H large dim a labels room safe
    MatrixRep out.heap out.value dim (Efficient.closure A (fun i => ls[i])) ∧
    Extension H out.heap ∧ out.heap.next≤H.next+closureNodes n ∧
    out.heap.allocatedWords≤H.allocatedWords+closureFootprint n ∧
    MatrixValid out.heap out.value dim (n*M) ∧
    out.bitOperations≤1024*(n+1)^3*fee q := by
  let av : MatrixValid H a dim M := ⟨A,mat,ab⟩
  rw [closure_exec_eq H large dim a labels M av room data safe]
  let core := closureCore H large dim a labels M av room data
  have repr := closure_core_exact H large dim a labels M av room data rank.live A mat
  rw [label_view_rank_rep H labels dim ls span rank,NumericalBit.closure_value,Total.closure_work_value] at repr
  exact ⟨repr,core.extended,core.next_le,core.words_le,core.bounded,core.charged⟩

def sourceClosure {n : Nat} (d : Source n) : Dense n :=
  Efficient.closure d.zero (fun i : Fin n => d.ranks[i.val])

theorem close_cast {q n m : Nat} (H : Heap q) (large : 12<2^q)
    (a labels : Word q) (eq : m=n) (dim : Dimension q n) (di : Dimension q m)
    (room : H.next+closureNodes m<2^q) (d : Source n) (M : Nat)
    (mat : MatrixRep H a dim d.zero) (ranks : RankRep H labels d.ranks.toList
      (by simp only [Vector.length_toList]; exact rank_space_for_dim dim) 4)
    (ab : MatrixBound M d.zero) (data : (n+1)*M<2^q) (safe : ClosureSafe H a di) :
    let out := closureExec H large di a labels room safe
    MatrixRep out.heap out.value dim (sourceClosure d) ∧
    Extension H out.heap ∧ out.heap.next≤H.next+closureNodes n ∧
    out.heap.allocatedWords≤H.allocatedWords+closureFootprint n ∧
    MatrixValid out.heap out.value dim (n*M) ∧
    out.bitOperations≤1024*(n+1)^3*fee q := by
  subst m
  exact close_core H large dim a labels room d.zero mat d.ranks _ ranks M ab data safe

theorem close_room_polynomial (A n next : Nat) (a : 0<A) (size : n≤32*A^2) (small : next≤9100*A^3) :
    next+closureNodes n≤12500*A^4 := by
  have nn := Nat.mul_le_mul size size
  have exp : (32*A^2)*(32*A^2)=1024*A^4 := by
    calc
      _=(32*32)*(A^2*A^2) := by ac_rfl
      _=_ := by rw [←Nat.pow_add]
  rw [exp] at nn
  have t := Nat.pow_le_pow_right a (show 3≤4 by decide)
  have p := Nat.pow_le_pow_right a (show 2≤4 by decide)
  have one : 1≤A^4 := Nat.one_le_pow _ _ a
  rw [closure_nodes_polynomial]
  simpa only [Nat.pow_two] using (show next+(3*(n*n)+5*n+1)≤12500*A^4 by omega)

theorem ranked_room (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let out := execute I b fit c pad neg
    out.heap.next+closureNodes r.size<2^(globalWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let out := execute I b fit c pad neg
  let A := N I+1
  have h : r.state.heap.next≤9008*A^3 :=
    (ProvenancePass.full_provenance_root I b fit c pad neg).2.2.2.2.2.2.1
  have s := result_size I b c r
  have a : 0<A := by dsimp [A]; omega
  have two := Nat.pow_le_pow_right a (show 2≤3 by decide)
  have one : 1≤A^3 := Nat.one_le_pow _ _ a
  have nxt : out.heap.next=r.state.heap.next+2*r.size+4 := by
    change (execute I b fit c pad neg).heap.next=_
    rw [execute_heap]
    exact (actual_frame I b fit c pad neg r (boundary_room I b fit c pad neg)).2.1
  have small : out.heap.next≤9100*A^3 := by change r.size≤32*A^2 at s; omega
  have poly := close_room_polynomial A r.size out.heap.next a s small
  have cap := quartic_capacity I b
  change out.heap.next+closureNodes r.size<_
  dsimp only [A] at poly
  omega

theorem zero_bound_actual (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    MatrixBound (3*2^b) d.zero := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  have sem := complete_source_correct I b fit c pad neg
  have canon : MatrixBound (3*2^b) (zeroA I c pad neg) := zero_and_unit_adjacency_bounded I b fit c pad neg 0
  rw [←sem.zero] at canon
  have transport {n m : Nat} (h : n=m) (d : Source n)
      (bound : MatrixBound (3*2^b) (cast (congrArg Source h) d).zero) : MatrixBound (3*2^b) d.zero := by
    subst m
    exact bound
  exact transport r.canonical d canon

theorem close_data_actual (I : Instance) (b : Nat) (c : Component) (neg : Bool)
    (r : ProvenancePass.Result I b c) : (r.size+1)*(3*2^b)<2^(globalWidth I b) := by
  rw [r.canonical]
  exact closure_data_margin I b c neg

end Ohlc.WitnessConstruction
