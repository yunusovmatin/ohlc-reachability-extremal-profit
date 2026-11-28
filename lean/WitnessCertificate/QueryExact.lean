import WitnessCertificate.QueryRecord
set_option autoImplicit false
set_option maxRecDepth 8192
set_option cleanup.letToHave false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness WitnessSchedule WitnessConstruction WitnessFinish WitnessIntegration MatrixStore
open TenStore (get componentAt signAt)
attribute [local irreducible] ProvenancePass.complete WitnessIntegration.sourceOf runBudget runOne construct

theorem selected_root_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q) (dim : Dimension q n)
    (a : QueryPacket q) (d : Source n) (t : Nat)
    (s : Selected H large sp dim a.handles d t a.terminal) :
    parseRoot (widened_large large) n (core d t).pool.layers.length (hitPacket large a.terminal)=
      some ((runCore d t).terminal.map (fun r => ⟨r,t⟩)) := by
  cases hit : a.terminal with
  | none =>
    have no : (runCore d t).terminal=none := by
      have h := s.exactRoot
      rw [hit] at h
      exact h.symm
    rw [hit_packet_none,no]
    rfl
  | some h =>
    obtain ⟨i,j,r,node,di,dj,dec,lookup,atNode,live,ni,nj,count,ct,gain,score⟩ := s.live h hit
    obtain ⟨i',j',left,right,_⟩ := atNode
    have named : h.root n=some ⟨familyKey (h.stage.map Fin.val) i' j',r.gain⟩ := by
      unfold Hit.root
      rw [checked_index_value _ _ left]
      change (some i').bind _=_
      dsimp only [Option.bind]
      rw [checked_index_value _ _ right]
      change rootView (h.stage.map Fin.val) i' j' (decodeWire h.score)=_
      rw [score]
      rfl
    have eq : r=⟨familyKey (h.stage.map Fin.val) i' j',r.gain⟩ := Option.some.inj (dec.symm.trans named)
    have key := lookup_stages (core d t).pool r.reference node lookup
    have valid : InStages (core d t).pool.layers.length (familyKey (h.stage.map Fin.val) i' j') := by
      rwa [show familyKey (h.stage.map Fin.val) i' j'=r.reference from (congrArg Root.reference eq).symm]
    have terminal : (runCore d t).terminal=some r := by
      rw [←s.exactRoot,hit]
      exact dec
    rw [hit_packet_present large h i' j' left right _ valid _ score,terminal,ct]
    exact congrArg (fun x => some (some (⟨x,t⟩ : RootClaim n))) eq.symm

structure QueryExact {w n : Nat} (large : 12<2^w) (id : Fin 10) (d : Source n) (t : Nat)
    (img : QueryImage w) : Prop where
  identity : img.hdr.id.val=id.val
  component : img.hdr.component.val=componentNumber (componentAt id)
  sign : img.hdr.negative.val=(if signAt id then 1 else 0)
  padding : img.hdr.padding.val=1
  dimension : img.hdr.dimension.val=n
  stages : img.hdr.stages.val=(core d t).pool.layers.length
  budget : img.hdr.budget.val=t
  root : parseRoot large n img.hdr.stages.val img.hdr.terminal=some ((runCore d t).terminal.map (fun r => ⟨r,t⟩))
  pool : decodeCells large n img.hdr.stages.val img.cells=some (poolImage (core d t).pool)
  length : img.cells.length=(img.hdr.stages.val+2)*(n*n)

theorem read_query_exact {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q) (d : Source n) (t : Nat)
    (ready : Ready H sp dim a.handles d t)
    (edges : ZeroEdges H large sp dim a.handles (core d t))
    (dir : DirRep H large sp dim a.handles.current.dir (core d t).pool)
    (count : a.handles.current.root.count.val=t)
    (s : Selected H large sp dim a.handles d t a.terminal) (closed : ClosedRefs (core d t).pool) :
    QueryExact (widened_large large) id d t (readQuery H large sp dim id a ready.count) := by
  rw [read_query_eq]
  refine ⟨rfl,rfl,rfl,rfl,ready.count,dir.length,count,?_,?_,?_⟩
  · change parseRoot (widened_large large) n a.handles.current.dir.length.val (hitPacket large a.terminal)=_
    rw [dir.length]
    exact selected_root_exact H large sp dim a d t s
  · exact collect_pool_exact H large sp dim a.handles d t ready edges dir closed
  · exact collect_pool_length H large sp dim a.handles

theorem constructed_ready (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    let c := componentAt id
    let neg := signAt id
    let r := ProvenancePass.complete I b fit c true neg
    let d := sourceOf I b fit c r (complete_room I b fit c true neg)
    let a := get (construct I b fit).arenas id
    Ready a.heap (StoredPreparation.record_space I b) r.dimension a.value.handles d (budget I.params c) := by
  let c := componentAt id
  let neg := signAt id
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  let a := get (construct I b fit).arenas id
  have h := actual_one_root I b fit c true neg
  change Ready a.heap _ r.dimension a.value.handles d (budget I.params c)
  dsimp only [a]
  rw [construct_query_at,h.heap,h.handles]
  exact actual_ready I b fit c true neg

def readConstructed (I : Instance) (b : Nat) (fit : InputFits I b)
    (out : World (globalWidth I b)) (eq : out=construct I b fit) (id : Fin 10) :
    QueryImage (globalWidth I b+1) :=
  let a := get out.arenas id
  let dim := (ProvenancePass.complete I b fit (componentAt id) true (signAt id)).dimension
  readQuery a.heap (global_large I b) (StoredPreparation.record_space I b) dim id a.value
    (by subst out; exact (constructed_ready I b fit id).count)

theorem constructed_query_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10) :
    let c := componentAt id
    let neg := signAt id
    let r := ProvenancePass.complete I b fit c true neg
    let d := sourceOf I b fit c r (complete_room I b fit c true neg)
    QueryExact (widened_large (global_large I b)) id d (budget I.params c)
      (readConstructed I b fit (construct I b fit) rfl id) := by
  let c := componentAt id
  let neg := signAt id
  let r := ProvenancePass.complete I b fit c true neg
  let d := sourceOf I b fit c r (complete_room I b fit c true neg)
  let a := get (construct I b fit).arenas id
  let t := budget I.params c
  have one := actual_one_root I b fit c true neg
  have h := original_query_root I b fit c true neg
  have route := construct_query_at I b fit id
  have edges : ZeroEdges a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension a.value.handles (core d t) := by
    dsimp only [a]
    rw [route,one.heap,one.handles]
    exact actual_zero_edges I b fit c true neg
  have dir : DirRep a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension a.value.handles.current.dir (core d t).pool := by
    dsimp only [a]
    rw [route,one.heap,one.handles]
    exact h.2.2.2.1
  have count : a.value.handles.current.root.count.val=t := by
    dsimp only [a]
    rw [route,one.handles]
    exact h.2.2.2.2.1
  have selected : Selected a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension a.value.handles d t a.value.terminal := by
    dsimp only [a]
    rw [route]
    exact one.selected
  exact read_query_exact a.heap (global_large I b) (StoredPreparation.record_space I b) r.dimension
    id a.value d t (constructed_ready I b fit id) edges dir count selected (actual_closed I b fit c true neg t)

end Ohlc.WitnessCertificate
