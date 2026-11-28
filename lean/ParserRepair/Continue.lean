import ParserRepair.Prefix
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def atExistingWidth (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) : BitWork (Option (CertificateImage (globalWidth I b+1))) :=
  let q := prefixAt (same.symm ▸ widened_large (global_large I b)) (cast (congrArg External same.symm) x)
  ⟨cast (congrArg (fun k=>Option (CertificateImage k)) same) q.value,q.bitOperations⟩

theorem at_existing_width (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) :
    atExistingWidth I b x w same=prefixAt (widened_large (global_large I b)) x := by
  subst w
  rfl

def rootShared {w q : Nat} (wide : Nat) (same : wide=w)
    (x : External w) (base : Nat) (hdr : QueryHeader w)
    (backed : base+15+22*headerCount hdr≤x.words.size) (space : 22*headerCount hdr+2<2^w)
    (large : 12<2^w) (data : Meta q) (raw : Weight) : BitWork Bool :=
  let x' := cast (congrArg External same.symm) x
  let h' := cast (congrArg QueryHeader same.symm) hdr
  @rootAt wide q x' base h' (by subst wide; exact backed) (by subst wide; exact space)
    (same.symm ▸ large) data raw

theorem root_shared_exact {w q : Nat} (wide : Nat) (same : wide=w)
    (x : External w) (base : Nat) (hdr : QueryHeader w)
    (backed : base+15+22*headerCount hdr≤x.words.size) (space : 22*headerCount hdr+2<2^w)
    (large : 12<2^w) (data : Meta q) (raw : Weight) :
    rootShared wide same x base hdr backed space large data raw=
      rootAt x base hdr backed space large data raw := by
  subst wide
  rfl

def queryShared (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (w : Nat) (same : w=globalWidth I b+1) : BitWork (Option Weight) :=
  let large := widened_large (global_large I b)
  let F := fee (parserWidth w)
  let m := metadata I b fit id
  if gate : shapeGate a.hdr m.value=true then
    let shape := (shape_gate_exact I b fit id a (by
      obtain ⟨rest,h⟩ := here
      exact query_header_facts large id _ rest a h)).mp gate
    let backed := physically_backed here
    let space := pool_space x trusted base _ backed
    let nodes := storedNodeCheck I b fit id x base a shape backed space
    if nodes.value.accepted then
      let score := scoreWork I b fit id
      let root := rootShared w same x base a.hdr backed space large m.value score.value
      ⟨if root.value then some score.value else none,
        m.bitOperations+nodes.bitOperations+score.bitOperations+root.bitOperations+128*F⟩
    else ⟨none,m.bitOperations+nodes.bitOperations+128*F⟩
  else ⟨none,m.bitOperations+128*F⟩

theorem query_shared_exact (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x) (base : Nat)
    (a : QueryImage (globalWidth I b+1)) (here : ParsedHere (widened_large (global_large I b)) id x base a)
    (w : Nat) (same : w=globalWidth I b+1) :
    queryShared I b fit id x trusted base a here w same=queryOne I b fit id x trusted base a here := by
  subst w
  rfl

def dispatchShared (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x)
    (w : Nat) (same : w=globalWidth I b+1) :
    (base : Nat) → (ids : List (Fin 10)) → (as : List (QueryImage (globalWidth I b+1))) →
    Frame (widened_large (global_large I b)) x.words.toList base ids as → BitWork (Option (List Weight))
  | _,[],[],_ => ⟨some [],32*fee (parserWidth w)⟩
  | base,i::ids,a::as,frame =>
    let F := fee (parserWidth w)
    let first := queryShared I b fit i x trusted base a (frame_step frame).1 w same
    match first.value with
    | none => ⟨none,first.bitOperations+128*F⟩
    | some z =>
      let rest := dispatchShared I b fit x trusted w same (advance base a.hdr) ids as (frame_step frame).2
      ⟨rest.value.map (z::·),first.bitOperations+rest.bitOperations+128*F⟩
  | _,[],_::_,frame => False.elim (by cases frame)
  | _,_::_,[],frame => False.elim (by cases frame)

theorem dispatch_shared_exact (I : Instance) (b : Nat) (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (trusted : BoundaryOK x)
    (w : Nat) (same : w=globalWidth I b+1) (base : Nat)
    (ids : List (Fin 10)) (as : List (QueryImage (globalWidth I b+1)))
    (frame : Frame (widened_large (global_large I b)) x.words.toList base ids as) :
    dispatchShared I b fit x trusted w same base ids as frame=CompleteVerifier.queriesWork I b fit x trusted base ids as frame := by
  subst w
  induction frame with
  | done => rw [dispatchShared,CompleteVerifier.queriesWork]
  | step base i ids a as rest parsed tail ih =>
    rw [dispatchShared,CompleteVerifier.queriesWork,query_shared_exact]
    dsimp only
    cases h : (queryOne I b fit i x trusted base a (frame_step (Frame.step base i ids a as rest parsed tail)).1).value <;>
      simp only [h,ih]

def outputShared {w : Nat} (wide : Nat) (same : wide=w) (large : 12<2^w) (scores : List Weight)
    (packet : OutputPacket w) : BitWork Bool :=
  @outputWork wide (same.symm ▸ large) scores (cast (congrArg OutputPacket same.symm) packet)

theorem output_shared_exact {w : Nat} (wide : Nat) (same : wide=w) (large : 12<2^w) (scores : List Weight)
    (packet : OutputPacket w) : outputShared wide same large scores packet=outputWork large scores packet := by
  subst wide
  rfl

def run (I : Instance) (b : Nat) (fit : InputFits I b) (x : External (globalWidth I b+1)) : BitWork Bool :=
  let config := configuration I b
  let w := config.value+1
  let same := congrArg (·+1) (configuration_value I b)
  let parsed := atExistingWidth I b x w same
  let first := config.bitOperations+parsed.bitOperations+320*fee (parserWidth w)
  match h : parsed.value with
  | none => ⟨false,first⟩
  | some img =>
    let old : (guardedParse x).value=some img := by
      have p := prefix_value I b x
      rw [prefix_eq] at p
      exact p.symm.trans ((congrArg BitWork.value (at_existing_width I b x w same)).symm.trans h)
    let frame := guarded_parse_good x img old
    let qs := dispatchShared I b fit x frame.1 w same 16 (List.finRange 10) img.queries frame.2.2
    match qs.value with
    | none => ⟨false,first+qs.bitOperations⟩
    | some scores =>
      let out := outputShared w same (widened_large (global_large I b)) scores img.output
      ⟨out.value,first+qs.bitOperations+out.bitOperations⟩

theorem repaired_value (I : Instance) (b : Nat) (fit : InputFits I b) (x : External (globalWidth I b+1)) :
    (run I b fit x).value=guarded fit x := by
  rw [←guarded_parsed_exact fit x]
  have px : (prefixAt (widened_large (global_large I b)) x).value=(guardedParse x).value := by
    have p := prefix_value I b x
    rw [prefix_eq] at p
    exact p
  unfold run guardedParsed
  dsimp only
  split
  · rename_i h
    rw [at_existing_width,px] at h
    simp only [h]
  · rename_i img h
    rw [at_existing_width,px] at h
    simp only [h,dispatch_shared_exact,CompleteVerifier.queries_work_value]
    cases e : gatherScores I b fit (List.finRange 10) img.queries <;>
      simp only [e,output_shared_exact,output_work_value]

end Ohlc.ParserRepair



