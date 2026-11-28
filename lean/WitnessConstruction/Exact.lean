import WitnessConstruction.Actual
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration
attribute [local irreducible] ProvenancePass.complete Bridge.vertices StoredPreparation.ranks
attribute [local irreducible] MatrixStore.copyMatrix StoredPreparation.store MatrixStore.loadPrepared pack

theorem rank_list_congr {q : Nat} (H : Heap q) (ptr : Word q) {xs ys : List Nat}
    (eq : xs=ys) (space : xs.length+2<2^q) (space' : ys.length+2<2^q) (kind : Nat)
    (rep : RankRep H ptr xs space kind) : RankRep H ptr ys space' kind := by
  subst ys
  exact rep

theorem rank_read_list {q n : Nat} (H : Heap q) (ptr : Word q) (dim : Dimension q n)
    (xs : List Nat) (length : xs.length=n) (space : xs.length+2<2^q)
    (rep : RankRep H ptr xs space 4) :
    (Preparation1A.readRanks H ptr n (rank_space_for_dim dim)).value.toList=xs := by
  have lemma {m : Nat} (h : m=n) (sp : m+2<2^q) :
      (Preparation1A.readRanks H ptr n (rank_space_for_dim dim)).value.toList=
        (packedRankValue H ptr m sp).toList := by
    subst m
    rw [Preparation1A.read_ranks_value]
  rw [lemma length space]
  apply List.ext_getElem
  · rw [Vector.length_toList]
  · intro i hi hj
    rw [Vector.getElem_toList]
    simpa [packedRankValue] using rep.contents ⟨i,hj⟩

theorem cast_pair {q n m : Nat} (e : n=m) (H : Heap q) (p : Storage.Matrices q)
    (dim : Dimension q n) (other : Dimension q m) (D : Scatter.Matrices m)
    (h : PairRep H p other D) : PairRep H p dim (cast (congrArg Scatter.Matrices e.symm) D) := by
  subst n
  exact h

theorem cast_owner (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    {n : Nat} (eq : n=(Bridge.vertices I).length) (H : Heap (globalWidth I b))
    (trail : ProvenancePass.Trail (globalWidth I b)) (D P : Scatter.Matrices (Bridge.vertices I).length)
    (h : ProvenancePass.Owned I b c pad neg H trail D P) :
    OwnerPayload H (global_large I b) (cast (congrArg Scatter.Matrices eq.symm) D)
      (cast (congrArg Scatter.Matrices eq.symm) P) := by
  subst n
  intro i j w finite
  change entries D.zero i j=.finite w at finite
  change ∃ p packet tail, entries P.zero i j=.finite (Int.ofNat p.val) ∧ NodeRep H p (global_large I b) packet tail
  have owner := h false i j
  change ProvenancePass.Owner I b c pad neg H trail false i j (entries D.zero i j) (entries P.zero i j) at owner
  rw [finite] at owner
  obtain ⟨p,e,packet,tail,wire,mem,node,dec,legal,src,dst,res,gain⟩ := owner
  exact ⟨p,packet,tail,wire,node⟩

structure Realises (I : Instance) (b : Nat) {n : Nat} (dim : Dimension (globalWidth I b) n)
    (d : Source n) (H : Heap (globalWidth I b)) (ptr : Word (globalWidth I b)) : Prop where
  endpoints : (readEndpoints H ptr (StoredPreparation.record_space I b) dim).value=(d.start,d.finish)
  edges : ∀i j,
    (readZeroEdge H (global_large I b) (StoredPreparation.record_space I b) ptr dim i j).value=
      (zeroTable d).lookup (edgeKey i j)
  dimension : (MatrixStore.loadPrepared H ptr (StoredPreparation.record_space I b)).value.count.val=n
  matrices : let f := (MatrixStore.loadPrepared H ptr (StoredPreparation.record_space I b)).value
             PairRep H ⟨f.zero,f.one⟩ dim ⟨d.zero,d.one⟩
  ranks : let f := (MatrixStore.loadPrepared H ptr (StoredPreparation.record_space I b)).value
          RankRep H f.labels d.ranks.toList (by simp only [Vector.length_toList]; exact rank_space_for_dim dim) 4
  owners : let f := (MatrixStore.loadPrepared H ptr (StoredPreparation.record_space I b)).value
           ∃ P : Scatter.Matrices n, PairRep H ⟨f.index,f.cache⟩ dim P ∧
             OwnerPayload H (global_large I b) ⟨d.zero,d.one⟩ P

theorem from_result_exact (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (room : r.state.heap.next+2*r.size+4<2^(globalWidth I b))
    (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep r.state.heap r.state.refs (global_dimension I b _ (canonical_size I)) D)
    (own : PairRep r.state.heap r.state.owners (global_dimension I b _ (canonical_size I)) P)
    (trail : ProvenancePass.Trail (globalWidth I b))
    (owned : ProvenancePass.Owned I b c pad neg r.state.heap trail D P)
    (numeric : r.tables.1=cast (congrArg Scatter.Matrices r.canonical.symm) D) :
    let out := fromResult I b fit c pad neg r room
    Realises I b r.dimension (sourceOf I b fit c r (rank_room room)) out.heap out.value := by
  let q := globalWidth I b
  let s := r.state
  let dim := r.dimension
  let h := (getIndices s.heap (global_large I b) s.header).value
  let rs := storedRanks I b fit c r room
  let d := sourceOf I b fit c r (rank_room room)
  let out := storedPack I b fit c pad neg r room h
  let f := (MatrixStore.loadPrepared out.heap out.value (StoredPreparation.record_space I b)).value
  let DD := cast (congrArg Scatter.Matrices r.canonical.symm) D
  let PP := cast (congrArg Scatter.Matrices r.canonical.symm) P
  have next : rs.heap.next=s.heap.next+2 := StoredPreparation.ranks_next I b fit s.heap s.header s.head (rank_room room)
  have old : Extension s.heap rs.heap := StoredPreparation.ranks_extension I b fit s.heap s.header s.head (rank_room room)
  have ready : rs.heap.next+2*r.size+2<2^q := by change s.heap.next+2*r.size+4<2^q at room; omega
  have oldScores := cast_pair r.canonical s.heap s.refs dim _ D num
  have oldOwners := cast_pair r.canonical s.heap s.owners dim _ P own
  have newScores := Preparation1A.pack_matrix_pair s.heap rs.heap old s.refs dim DD oldScores
  have newOwners := Preparation1A.pack_matrix_pair s.heap rs.heap old s.owners dim PP oldOwners
  have packed := pack_exact rs.heap (global_large I b) (StoredPreparation.record_space I b) dim h
    s.refs s.owners rs.value c pad neg ready DD PP newScores newOwners
  change f=fields (global_large I b) dim h s.refs f.index s.owners.one rs.value c pad neg ∧
    f.index.val<out.heap.next ∧ PairRep out.heap ⟨f.zero,f.one⟩ dim DD ∧
    PairRep out.heap ⟨f.index,f.cache⟩ dim PP at packed
  have afterRanks : Extension rs.heap out.heap :=
    (pack_frame rs.heap (global_large I b) (StoredPreparation.record_space I b) dim h
      s.refs s.owners rs.value c pad neg ready).1
  have start : f.start=endpointWord dim h.start := congrArg StoredPreparation.Fields.start packed.1
  have finish : f.finish=endpointWord dim (StoredPreparation.finishIndex h c.terminal) :=
    congrArg StoredPreparation.Fields.finish packed.1
  have count : f.count.val=r.size := congrArg (fun z : StoredPreparation.Fields q => z.count.val) packed.1
  have label : f.labels=rs.value := congrArg StoredPreparation.Fields.labels packed.1
  obtain ⟨heapEq,ptrEq⟩ := from_result_value I b fit c pad neg r room
  dsimp only
  rw [heapEq,ptrEq]
  change Realises I b dim d out.heap out.value
  refine ⟨?_,?_,count,?_,?_,?_⟩
  · change (checkedIndex r.size f.start.val,checkedIndex r.size f.finish.val)=
      (checkedIndex r.size h.start.val,checkedIndex r.size (StoredPreparation.finishIndex h c.terminal).val)
    rw [start,finish,endpoint_value,endpoint_value]
  · intro i j
    rw [zero_edge_lookup,stored_zero_exact (extension_trans old afterRanks) (global_large I b) _ dim out.value
      s.refs s.owners DD PP oldScores oldOwners (cast_owner I b c pad neg r.canonical s.heap trail D P owned)
      packed.2.2.1 packed.2.2.2]
    dsimp only [d,sourceOf,ProvenancePass.leaf]
    simp only [Fin.cast_cast,Fin.cast_refl,Option.map_map]
    rfl
  · have dz : d.zero=DD.zero := congrArg Scatter.Matrices.zero numeric
    have du : d.one=DD.one := congrArg Scatter.Matrices.one numeric
    change PairRep out.heap ⟨f.zero,f.one⟩ dim ⟨d.zero,d.one⟩
    rw [dz,du]
    exact packed.2.2.1
  · let xs := (GraphBit.rankListBits I b (Preparation.buildCache I).value (Bridge.vertices I)).value
    have length : xs.length=r.size := (GraphBit.rank_list_length I b _ _).trans r.canonical.symm
    have read := StoredPreparation.ranks_rep I b fit s.heap s.header s.head (rank_room room)
    have rankEq : d.ranks.toList=xs := rank_read_list rs.heap rs.value dim xs length
      (Preparation1A.rank_space I b _ _ rfl) read
    change RankRep out.heap f.labels d.ranks.toList _ 4
    rw [label]
    exact rank_list_congr out.heap rs.value rankEq.symm _ _ 4
      (StoredPreparation.rank_rep_extension afterRanks rs.value xs (Preparation1A.rank_space I b _ _ rfl) 4 read)
  · refine ⟨PP,packed.2.2.2,?_⟩
    have matrices (v : Scatter.Matrices r.size) : (⟨v.zero,v.one⟩ : Scatter.Matrices r.size)=v := by cases v; rfl
    change OwnerPayload out.heap (global_large I b) ⟨r.tables.1.zero,r.tables.1.one⟩ PP
    rw [matrices,numeric]
    exact payload_frame (extension_trans old afterRanks) (global_large I b) DD PP
      (cast_owner I b c pad neg r.canonical s.heap trail D P owned)

end Ohlc.WitnessConstruction

