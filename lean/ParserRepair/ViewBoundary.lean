import ParserRepair.Views
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

def viewGuardAt {w : Nat} (large : 12<2^w) (x : External w) : BitWork (Option (View w)) :=
  let F := fee (parserWidth w)
  let cap := doubleWork (parserWidth w) w 1 0
  let eq : cap.value=2^w := by rw [double_value,Nat.one_mul]
  let fixed := preflightFee x+cap.bitOperations+64*F
  if boundaryAt x cap.value then
    let body := checkPackedAt x.words large cap.value eq
    ⟨body.value,fixed+body.bitOperations⟩
  else ⟨none,fixed⟩

theorem view_guard_refines {w : Nat} (large : 12<2^w) (x : External w) :
    (viewGuardAt large x).value=(prefixAt large x).value.map viewOf ∧
    (viewGuardAt large x).bitOperations≤(prefixAt large x).bitOperations := by
  unfold viewGuardAt prefixAt
  dsimp only
  split
  · rename_i good
    simp only [if_pos good]
    obtain ⟨v,c⟩ := check_packed_refines x.words large (doubleWork (parserWidth w) w 1 0).value
      (by rw [double_value,Nat.one_mul])
    exact ⟨v,Nat.add_le_add_left c _⟩
  · rename_i bad
    simp only [if_neg bad]
    exact ⟨rfl,Nat.le_refl _⟩

def viewWithWidth (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) : BitWork (Option (View (globalWidth I b+1))) :=
  let out := viewGuardAt (same.symm ▸ widened_large (global_large I b)) (cast (congrArg External same.symm) x)
  ⟨cast (congrArg (fun k=>Option (View k)) same) out.value,out.bitOperations⟩

theorem view_with_width_exact (I : Instance) (b : Nat) (x : External (globalWidth I b+1))
    (w : Nat) (same : w=globalWidth I b+1) :
    viewWithWidth I b x w same=viewGuardAt (widened_large (global_large I b)) x := by
  subst w
  rfl

def checkedView (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    BitWork (Option (View (globalWidth I b+1))) :=
  let setup := configuration I b
  let width := setup.value+1
  let parsed := viewWithWidth I b x width (congrArg (·+1) (configuration_value I b))
  ⟨parsed.value,setup.bitOperations+parsed.bitOperations+64*fee (parserWidth width)⟩

theorem checked_view_refines (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (checkedView I b x).value=(guardedParse x).value.map viewOf ∧
    (checkedView I b x).bitOperations≤(parseConfigured I b x).bitOperations := by
  unfold checkedView
  rw [prefix_eq]
  dsimp only
  rw [view_with_width_exact]
  obtain ⟨same,cost⟩ := view_guard_refines (widened_large (global_large I b)) x
  have p := prefix_value I b x
  rw [prefix_eq] at p
  dsimp only at p
  rw [same,p,configuration_value]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_left cost _) _⟩

theorem checked_view_polynomial (I : Instance) (b : Nat) (x : External (globalWidth I b+1)) :
    (checkedView I b x).bitOperations≤50000000000*(scale I b x)^3 :=
  Nat.le_trans (checked_view_refines I b x).2 (prefix_polynomial I b x)

theorem query_slots_from_frame {w : Nat} (x : External w) (large : 12<2^w)
    (id : Fin 10) (base : Nat) (a : QueryImage w) (rest : List (Word w))
    (parsed : takePackedQuery large id (x.words.toList.drop base)=some (a,rest)) :
    takePackedSlots (headerCount a.hdr) (x.words.toList.drop (base+15))=some (a.cells,rest) := by
  have enough := pool_backed x.words base large id a rest parsed
  have read := read_block_at x.words 15 base (by omega)
  unfold takePackedQuery at parsed
  rw [read] at parsed
  dsimp only at parsed
  cases h : headerOfFields (readBlock x.words 15 base (by omega)).value with
  | none => simp only [h] at parsed; cases parsed
  | some hdr =>
    rw [h] at parsed
    dsimp only at parsed
    split at parsed
    · change (match takePackedSlots (headerCount hdr) (x.words.toList.drop (base+15)) with
        | none => none
        | some (nodes,rest) =>
          if (decodeCells large hdr.dimension.val hdr.stages.val nodes).isSome then
            some ((⟨hdr,nodes⟩ : QueryImage w),rest) else none)=some (a,rest) at parsed
      cases e : takePackedSlots (headerCount hdr) (x.words.toList.drop (base+15)) with
      | none => simp only [e] at parsed; cases parsed
      | some p =>
        obtain ⟨nodes,tail⟩ := p
        rw [e] at parsed
        dsimp only at parsed
        split at parsed
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj parsed)
          exact e
        · cases parsed
    · cases parsed

/-- Adapter for the unchanged continuation, outside the view-only prefix.
    Its source is the already validated physical allocation. -/
def loadViews {w : Nat} (x : External w) :
    List (QueryHeader w) → Nat → BitWork (Option (List (QueryImage w)))
  | [],_ => ⟨some [],32*fee (parserWidth w)⟩
  | hdr::hs,base =>
    let F := fee (parserWidth w)
    if backed : base+15+22*headerCount hdr≤x.words.size then
      let p := packSlots x.words (headerCount hdr) (base+15) backed
      let fixed := p.bitOperations+128*F
      match p.value with
      | none => ⟨none,fixed⟩
      | some ps =>
        let tail := loadViews x hs (advance base hdr)
        ⟨tail.value.map (fun as => (⟨hdr,ps⟩:QueryImage w)::as),fixed+tail.bitOperations⟩
    else ⟨none,128*F⟩

theorem load_views_exact {w : Nat} {x : External w} {large : 12<2^w} {base : Nat}
    {ids : List (Fin 10)} {as : List (QueryImage w)} (frame : Frame large x.words.toList base ids as) :
    (loadViews x (as.map (·.hdr)) base).value=some as := by
  induction frame with
  | done => rfl
  | step base id ids a as rest parsed tail ih =>
    have h := physically_backed (show ParsedHere large id x base a from ⟨rest,parsed⟩)
    simp only [List.map_cons,loadViews,dif_pos h,pack_slots_exact,query_slots_from_frame x large id base a rest parsed,
      Option.map_some,ih]

end Ohlc.ParserRepair

