import WitnessSchedule.ActualData
import WitnessSchedule.Compose
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option cleanup.letToHave false
namespace Ohlc.WitnessSchedule
open Weighted Tropical Total Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction MatrixStore
attribute [local irreducible] ProvenancePass.complete executeZero executeUnit WitnessIntegration.sourceOf MatrixStore.loadPrepared continueRun

def emptyDirectory (q : Nat) : Directory q := ⟨zeroWord q,zeroWord q⟩

structure QueryHandles (q : Nat) where
  zero : ZeroHandles q
  current : Current q

structure QueryOK {q n : Nat} (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (out : Action q (QueryHandles q)) (state : Witness.State n)
    (zeroRun : Action q (ZeroHandles q)) (t A k L : Nat) : Prop where
  zero : out.value.zero=zeroRun.value
  frame : Extension zeroRun.heap out.heap
  root : RootRep out.heap dim out.value.current.root state.roots
  directory : DirRep out.heap large space dim out.value.current.dir state.pool
  count : out.value.current.root.count.val=t
  address : out.heap.next<2^q
  words : out.heap.allocatedWords≤500000*A^6+14+(slots t+2)*stepWords n
  cost : out.bitOperations≤100000000000000000*A^6*(k+1)*L^2

structure QueryResult {q n : Nat} (large : 12<2^q) (space : 14<2^q) (dim : Dimension q n)
    (state : Witness.State n) (z : Action q (ZeroHandles q)) (t A k L : Nat) where
  out : Action q (QueryHandles q)
  ok : QueryOK large space dim out state z t A k L

def continueAtStoredCount {q n : Nat} (m : Nat) (eq : m=n) (H : Heap q) (large : 12<2^q)
    (sp : 14<2^q) (dim : Dimension q n) (dir : Directory q) (z u : RootWords q) (t : Nat)
    (p : Pool n) (zs us : Roots n) (MZ MU : Nat)
    (pd : DirRep H large sp dim dir p) (zr : RootRep H dim z zs) (ur : RootRep H dim u us)
    (zc : zs.count=0) (uc : us.count=1)
    (zm : MatrixBound MZ zs.matrix) (um : MatrixBound MU us.matrix)
    (data : (t+1)*(MZ+MU+MZ)<2^q) (tw : t<2^q) (room : H.next+(slots t+2)*stepSpan n<2^q) :
    RunResult H large sp dim (continuationSpec p zs us t) (t*(MZ+MU+MZ)) (slots t+2) := by
  subst n
  exact continueRun H large sp dim dir z u t p zs us MZ MU pd zr ur zc uc zm um data tw room

theorem zero_front_charge (z F : Nat) : z+8*F≤z+0+256*F := by omega

theorem query_extra_charge (z u f g rest F : Nat)
    (hc : u≤z+125*F) (hf : f≤44*F) (hg : g≤44*F) :
    u+f+g+rest+16*F≤z+rest+256*F := by omega

theorem query_words_sum (z u r A s : Nat) (prefixSize : z≤500000*A^6)
    (unitSize : u=z+14) (suffixSize : r≤u+s) : r≤500000*A^6+14+s := by omega

def executeAtZero (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (t : Nat) (small : t≤I.params.K) (h : t=0) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    QueryResult (global_large I b) (StoredPreparation.record_space I b) r.dimension
      (core d t) (executeZero I b fit c pad neg) t (N I+1) (ceilLog2 (I.params.K+1)) (combinedWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let q := globalWidth I b
  let large := global_large I b
  let sp := StoredPreparation.record_space I b
  let Z := executeZero I b fit c pad neg
  let pool := WitnessIntegration.initial d
  let zs := zeroRoots pool.zero
  have prefixBound := zero_prefix_budget I b fit c pad neg
  have size : r.size≤32*(N I+1)^2 := result_size I b c r
  let current : Current q := ⟨emptyDirectory q,zeroRoot Z.value.closure⟩
  let out : Action q (QueryHandles q) := ⟨⟨Z.value,current⟩,Z.heap,Z.bitOperations+8*fee q⟩
  have r0 : RootRep Z.heap r.dimension current.root zs := zero_root_actual I b fit c pad neg
  have p0 : DirRep Z.heap large sp r.dimension current.dir pool :=
    ⟨.empty,rfl,Nat.zero_le _⟩
  change QueryResult large sp r.dimension (core d t) Z t _ _ _
  rw [core,if_pos h]
  refine ⟨out,⟨rfl,extension_refl _,r0,p0,h.symm,(zero_boundary_root I b fit c pad neg).2.2.2.2.2.2.1,?_,?_⟩⟩
  · exact Nat.le_trans prefixBound.1 (by omega)
  · have cap := total_query_charge I b r.size t Z.bitOperations 0 small size prefixBound.2 (Nat.zero_le _)
    change Z.bitOperations+8*fee q≤_
    exact Nat.le_trans (zero_front_charge Z.bitOperations (fee q)) cap

def executeAtPositive (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (t : Nat) (small : t≤I.params.K) (h : t≠0) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    QueryResult (global_large I b) (StoredPreparation.record_space I b) r.dimension
      (core d t) (executeZero I b fit c pad neg) t (N I+1) (ceilLog2 (I.params.K+1)) (combinedWidth I b) := by
  let r := ProvenancePass.complete I b fit c pad neg
  let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
  let q := globalWidth I b
  let large := global_large I b
  let sp := StoredPreparation.record_space I b
  let Z := executeZero I b fit c pad neg
  let pool := WitnessIntegration.initial d
  let zs := zeroRoots pool.zero
  have prefixBound := zero_prefix_budget I b fit c pad neg
  have size : r.size≤32*(N I+1)^2 := result_size I b c r
  let U := executeUnit I b fit c pad neg
  let f := MatrixStore.loadPrepared U.heap U.value.zero.boundary sp
  let u := MatrixStore.loadPrepared U.heap U.value.unit sp
  let us := (install pool (unit d) 1).roots
  let pu := (install pool (unit d) 1).pool
  let head := initialDir large U.value.unit
  let zw := zeroRoot U.value.zero.closure
  let uw := initialRoot large u.value.zero
  have up := actual_unit_layer I b fit c pad neg
  have reps := start_roots I b fit c pad neg
  have known : U.heap.next≤12600*(N I+1)^4+1 := by
    have hz := zero_heap_bound I b fit c pad neg
    exact Nat.le_trans (Nat.le_of_eq up.2.2.2.2.2.2.1) (Nat.add_le_add_right hz 1)
  have room := total_room I b r.size t U.heap.next small size known
  have margin : (t+1)*(r.size*(3*2^b)+3*2^b+r.size*(3*2^b))<2^q := by
    rw [r.canonical]
    exact PowerStore.query_numerical_margin I b c neg t small
  have ub : MatrixBound (3*2^b) us.matrix := by
    change MatrixBound (3*2^b) (freshRoots 0 1 (unit d)).matrix
    rw [unit_numeric_actual I b fit c pad neg]
    exact original_unit_bound I b fit c pad neg
  let tail := continueAtStoredCount f.value.count.val (original_count I b fit c pad neg) U.heap large sp
    r.dimension head zw uw t pu zs us (r.size*(3*2^b)) (3*2^b)
    (start_dir I b fit c pad neg) reps.2 reps.1 rfl rfl
    (original_zero_root_bound I b fit c pad neg) ub margin (t_fits I b t small) room
  let out : Action q (QueryHandles q) := ⟨⟨U.value.zero,tail.out.value⟩,tail.out.heap,
    U.bitOperations+f.bitOperations+u.bitOperations+tail.out.bitOperations+16*fee q⟩
  have spec : core d t=continuationSpec pu zs us t := by rw [core,if_neg h]; rfl
  have count : tail.out.value.root.count.val=t := by
    rw [tail.ok.root.2.2,←spec]
    exact core_count d t
  change QueryResult large sp r.dimension (core d t) Z t _ _ _
  rw [spec]
  refine ⟨out,⟨up.1,extension_trans up.2.1 tail.ok.frame,tail.ok.root,tail.ok.dir,count,
    Nat.lt_of_le_of_lt tail.ok.next room,?_,?_⟩⟩
  · have w : tail.out.heap.allocatedWords≤U.heap.allocatedWords+(slots t+2)*stepWords r.size := tail.ok.words
    have uWords : U.heap.allocatedWords=Z.heap.allocatedWords+14 := up.2.2.2.2.2.2.2.1
    have zWords : Z.heap.allocatedWords≤500000*(N I+1)^6 := prefixBound.1
    exact query_words_sum _ _ _ _ _ zWords uWords w
  · have uCost : U.bitOperations≤Z.bitOperations+125*fee q := up.2.2.2.2.2.2.2.2
    have fCost : f.bitOperations≤44*fee q := Nat.le_of_eq (load_prepared_cost _ _ _)
    have readCost : u.bitOperations≤44*fee q := Nat.le_of_eq (load_prepared_cost _ _ _)
    have tailCost := tail.ok.cost
    have cap := total_query_charge I b r.size t Z.bitOperations tail.out.bitOperations small size prefixBound.2 tailCost
    change U.bitOperations+f.bitOperations+u.bitOperations+tail.out.bitOperations+16*fee q≤_
    exact Nat.le_trans (query_extra_charge _ _ _ _ _ _ uCost fCost readCost) cap

def executeAt (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (t : Nat) (small : t≤I.params.K) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    QueryResult (global_large I b) (StoredPreparation.record_space I b) r.dimension
      (core d t) (executeZero I b fit c pad neg) t (N I+1) (ceilLog2 (I.params.K+1)) (combinedWidth I b) := by
  if h : t=0 then
    exact executeAtZero I b fit c pad neg t small h
  else
    exact executeAtPositive I b fit c pad neg t small h

end Ohlc.WitnessSchedule
