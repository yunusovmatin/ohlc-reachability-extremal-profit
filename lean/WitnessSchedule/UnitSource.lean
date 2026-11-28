import WitnessConstruction
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 850000
namespace Ohlc.WitnessSchedule
open Weighted Tropical Efficient Witness Storage Bit Arena CanonicalArena WitnessIntegration WitnessConstruction
attribute [local irreducible] ProvenancePass.complete MatrixStore.copyMatrix StoredPreparation.store MatrixStore.loadPrepared

theorem pack_one_handles {q n : Nat} (H : Heap q) (large : 12<2^q) (space : 14<2^q)
    (dim : Dimension q n) (p : IndexPacket q) (scores owners : Storage.Matrices q) (labels : Word q)
    (c : Component) (pad neg : Bool) (room : H.next+2*n+2<2^q) :
    let out := pack H large space dim p scores owners labels c pad neg room
    let f := (MatrixStore.loadPrepared out.heap out.value space).value
    f.one=scores.one ∧ f.cache=owners.one := by
  let m := MatrixStore.copyMatrix H large owners.zero dim (show H.next+2*n+1<2^q by omega)
  have hn : m.heap.next=H.next+2*n+1 := copy_next H large owners.zero dim _
  let f := fields large dim p scores m.value owners.one labels c pad neg
  let s := StoredPreparation.store m.heap space f (show m.heap.next+1<2^q by omega)
  have eq := MatrixStore.load_prepared_exact s.heap s.value space f
    (StoredPreparation.store_node m.heap space f (show m.heap.next+1<2^q by omega))
  change (MatrixStore.loadPrepared s.heap s.value space).value.one=scores.one ∧
    (MatrixStore.loadPrepared s.heap s.value space).value.cache=owners.one
  rw [eq]
  exact ⟨rfl,rfl⟩

theorem zero_unit_handles (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let out := executeZero I b fit c pad neg
    let f := (MatrixStore.loadPrepared out.heap out.value.boundary (StoredPreparation.record_space I b)).value
    f.one=r.state.refs.one ∧ f.cache=r.state.owners.one ∧ Extension r.state.heap out.heap := by
  let r := ProvenancePass.complete I b fit c pad neg
  let room := boundary_room I b fit c pad neg
  let p := execute I b fit c pad neg
  let rs := storedRanks I b fit c r room
  let header := (getIndices r.state.heap (global_large I b) r.state.header).value
  let out := executeZero I b fit c pad neg
  let sp := StoredPreparation.record_space I b
  have hn : rs.heap.next=r.state.heap.next+2 :=
    StoredPreparation.ranks_next I b fit r.state.heap r.state.header r.state.head (rank_room room)
  have pr : rs.heap.next+2*r.size+2<2^(globalWidth I b) := by
    have h : r.state.heap.next+2*r.size+4<2^(globalWidth I b) := room
    omega
  have pair : (MatrixStore.loadPrepared p.heap p.value sp).value.one=r.state.refs.one ∧
      (MatrixStore.loadPrepared p.heap p.value sp).value.cache=r.state.owners.one := by
    dsimp only [p]
    rw [execute_heap I b fit c pad neg,execute_value I b fit c pad neg]
    obtain ⟨h,v⟩ := from_result_value I b fit c pad neg r room
    rw [h,v]
    exact pack_one_handles rs.heap (global_large I b) sp r.dimension header
      r.state.refs r.state.owners rs.value c pad neg pr
  have zero := zero_boundary_root I b fit c pad neg
  have extension : Extension p.heap out.heap := zero.2.2.1
  have eq : (MatrixStore.loadPrepared out.heap out.value.boundary sp).value=
    (MatrixStore.loadPrepared p.heap p.value sp).value := by
    rw [zero.1]
    exact load_frame extension _ (boundary_live I b fit c pad neg) _
  dsimp only
  rw [eq]
  exact ⟨pair.1,pair.2,extension_trans (execute_bounds I b fit c pad neg).1 extension⟩

def duplicate {q : Nat} (p : Word q) : Storage.Matrices q := ⟨p,p⟩

theorem read_unit_frame {q n : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (dim : Dimension q n) (a p : Word q) (D P : Dense n)
    (score : MatrixRep H a dim D) (owner : MatrixRep H p dim P)
    (payload : OwnerPayload H large ⟨D,D⟩ ⟨P,P⟩) (i j : Fin n) :
    (ProvenancePass.readLeaf J large (duplicate a) (duplicate p) dim true i j).value=
      (ProvenancePass.readLeaf H large (duplicate a) (duplicate p) dim true i j).value := by
  have h := zero_read_same ext large dim (duplicate a) (duplicate a) (duplicate p) (duplicate p) ⟨D,D⟩ ⟨P,P⟩
    ⟨score,score⟩ ⟨owner,owner⟩
    ⟨matrix_rep_extension ext a dim D score,matrix_rep_extension ext a dim D score⟩
    ⟨matrix_rep_extension ext p dim P owner,matrix_rep_extension ext p dim P owner⟩ payload i j
  exact h

theorem unit_frame_at_result (I : Instance) (b : Nat) (c : Component) (pad neg : Bool)
    (r : ProvenancePass.Result I b c) (J : Heap (globalWidth I b)) (ext : Extension r.state.heap J)
    (D P : Scatter.Matrices (Bridge.vertices I).length)
    (num : PairRep r.state.heap r.state.refs (global_dimension I b _ (canonical_size I)) D)
    (own : PairRep r.state.heap r.state.owners (global_dimension I b _ (canonical_size I)) P)
    (trail : ProvenancePass.Trail (globalWidth I b))
    (valid : ProvenancePass.Owned I b c pad neg r.state.heap trail D P)
    (i j : Fin r.size) :
    (ProvenancePass.readLeaf J (global_large I b) (duplicate r.state.refs.one)
      (duplicate r.state.owners.one) r.dimension true i j).value=
      (ProvenancePass.leaf I b c r true (Fin.cast r.canonical i) (Fin.cast r.canonical j)).value := by
  cases r with
  | mk n dim eq s ts cost =>
    subst n
    have payload : OwnerPayload s.heap (global_large I b) ⟨D.one,D.one⟩ ⟨P.one,P.one⟩ := by
      intro i j w h
      have cell := valid true i j
      change ProvenancePass.Owner I b c pad neg s.heap trail true i j (entries D.one i j) (entries P.one i j) at cell
      change entries D.one i j=.finite w at h
      rw [h] at cell
      obtain ⟨p,e,packet,tail,wire,mem,node,dec,legal,src,dst,res,gain⟩ := cell
      exact ⟨p,packet,tail,wire,node⟩
    exact read_unit_frame ext (global_large I b) dim s.refs.one s.owners.one D.one P.one num.one own.one payload i j

theorem zero_unit_value (I : Instance) (b : Nat) (fit : InputFits I b) (c : Component) (pad neg : Bool) :
    let r := ProvenancePass.complete I b fit c pad neg
    let d := sourceOf I b fit c r (complete_room I b fit c pad neg)
    let z := executeZero I b fit c pad neg
    let f := (MatrixStore.loadPrepared z.heap z.value.boundary (StoredPreparation.record_space I b)).value
    ∀ {J : Heap (globalWidth I b)}, Extension z.heap J → ∀ i j : Fin r.size,
      (ProvenancePass.readLeaf J (global_large I b) (duplicate f.one) (duplicate f.cache)
        r.dimension true i j).value.map (fun (_,e,w) => (e,w))=d.pick true i j := by
  let r := ProvenancePass.complete I b fit c pad neg
  let z := executeZero I b fit c pad neg
  let f := (MatrixStore.loadPrepared z.heap z.value.boundary (StoredPreparation.record_space I b)).value
  dsimp only
  intro J ext i j
  have root := zero_unit_handles I b fit c pad neg
  obtain ⟨num,_,_,_,_,_,_,_,_,_,_,_,trail,P,walk,order,own,valid,scores,leaves⟩ :=
    ProvenancePass.full_provenance_root I b fit c pad neg
  rw [root.1,root.2.1,unit_frame_at_result I b c pad neg r J (extension_trans root.2.2 ext)
    (ProvenancePass.scores I b c pad neg) P num own trail valid]
  rfl

end Ohlc.WitnessSchedule

