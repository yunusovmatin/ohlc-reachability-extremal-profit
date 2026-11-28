import ParserRepair.Memory
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.ParserRepair
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier

/-- The retained view has at most ten fixed-size headers. Payload words
    remain in the original read-only backing store. -/
structure View (w : Nat) where
  output : OutputPacket w
  headers : List (QueryHeader w)

def viewOf {w : Nat} (img : CertificateImage w) : View w :=
  ⟨img.output,img.queries.map (·.hdr)⟩

def checkQueryAt {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (id : Fin 10) (base : Nat) : BitWork (Option (QueryHeader w)) :=
  let F := fee (parserWidth w)
  if front : base+15≤x.size then
    let block := readBlock x 15 base front
    let fixed := block.bitOperations+4096*F
    match headerOfFields block.value with
    | none => ⟨none,fixed⟩
    | some h =>
      if headerGate large cap eq id h then
        if backed : base+15+22*headerCount h≤x.size then
          let test := scanSyntax x large cap eq h.dimension.val h.stages.val (headerCount h) (base+15) backed 0
          ⟨if test.value then some h else none,fixed+test.bitOperations⟩
        else ⟨none,fixed⟩
      else ⟨none,fixed⟩
  else ⟨none,32*F⟩

theorem check_query_refines {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (id : Fin 10) (base : Nat) :
    (checkQueryAt x large cap eq id base).value=(queryAt x large cap eq id base).value.map (·.hdr) ∧
    (checkQueryAt x large cap eq id base).bitOperations≤(queryAt x large cap eq id base).bitOperations := by
  unfold checkQueryAt queryAt
  by_cases front : base+15≤x.size
  · simp only [dif_pos front]
    cases found : headerOfFields (readBlock x 15 base front).value with
    | none => exact ⟨rfl,Nat.le_refl _⟩
    | some hdr =>
      by_cases good : headerGate large cap eq id hdr=true
      · simp only [if_pos good]
        by_cases h : base+15+22*headerCount hdr≤x.size
        · simp only [dif_pos h]
          by_cases yes : (scanSyntax x large cap eq hdr.dimension.val hdr.stages.val (headerCount hdr) (base+15) h 0).value=true
          · have actual := congrArg BitWork.value (scan_syntax_correspondence x large cap eq
              hdr.dimension.val hdr.stages.val (headerCount hdr) (base+15) h 0)
            dsimp only at actual
            rw [scan_slots_value] at actual
            have packed : ∃ p, (packSlots x (headerCount hdr) (base+15) h).value=some p := by
              rw [pack_slots_exact]
              cases e : takePackedSlots (headerCount hdr) (x.toList.drop (base+15)) with
              | none => rw [e,validSlots] at actual; rw [yes] at actual; cases actual
              | some p => exact ⟨p.1,rfl⟩
            obtain ⟨p,hp⟩ := packed
            simp only [if_pos yes,hp,Option.map_some]
            exact ⟨trivial,Nat.le_add_right _ _⟩
          · simp only [if_neg yes]
            exact ⟨rfl,Nat.le_refl _⟩
        · simp only [dif_neg h]
          exact ⟨rfl,Nat.le_refl _⟩
      · simp only [if_neg good]
        exact ⟨rfl,Nat.le_refl _⟩
  · simp only [dif_neg front]
    exact ⟨rfl,Nat.le_refl _⟩
def checkQueriesAt {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w) :
    List (Fin 10) → Nat → BitWork (Option (List (QueryHeader w)))
  | [],base => ⟨if x.size≤base then some [] else none,32*fee (parserWidth w)⟩
  | id::ids,base =>
    let q := checkQueryAt x large cap eq id base
    let fixed := q.bitOperations+128*fee (parserWidth w)
    match q.value with
    | none => ⟨none,fixed⟩
    | some hdr =>
      let rest := checkQueriesAt x large cap eq ids (advance base hdr)
      ⟨rest.value.map (hdr::·),fixed+rest.bitOperations⟩

theorem check_queries_refine {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) (ids : List (Fin 10)) (base : Nat) :
    (checkQueriesAt x large cap eq ids base).value=(queriesAt x large cap eq ids base).value.map (List.map (·.hdr)) ∧
    (checkQueriesAt x large cap eq ids base).bitOperations≤(queriesAt x large cap eq ids base).bitOperations := by
  induction ids generalizing base with
  | nil =>
    simp only [checkQueriesAt,queriesAt]
    split <;> exact ⟨rfl,Nat.le_refl _⟩
  | cons id ids ih =>
    obtain ⟨same,small⟩ := check_query_refines x large cap eq id base
    rw [checkQueriesAt,queriesAt]
    dsimp only
    rw [same]
    cases a : (queryAt x large cap eq id base).value with
    | none =>
      exact ⟨rfl,Nat.add_le_add_right small _⟩
    | some img =>
      obtain ⟨value,cost⟩ := ih (advance base img.hdr)
      simp only [Option.map_some]
      refine ⟨?_,Nat.add_le_add (Nat.add_le_add_right small _) cost⟩
      rw [value]
      cases (queriesAt x large cap eq ids (advance base img.hdr)).value <;> rfl

def checkPackedAt {w : Nat} (x : Array (Word w)) (large : 12<2^w) (cap : Nat) (eq : cap=2^w) :
    BitWork (Option (View w)) :=
  let F := fee (parserWidth w)
  if backed : 16≤x.size then
    let block := readBlock x 16 0 (by omega)
    let fixed := block.bitOperations+8192*F
    match outputOfFields block.value with
    | none => ⟨none,fixed⟩
    | some out =>
      if outputGate large cap eq out then
        let qs := checkQueriesAt x large cap eq (List.finRange 10) 16
        ⟨qs.value.map (fun a=>⟨out,a⟩),fixed+qs.bitOperations⟩
      else ⟨none,fixed⟩
  else ⟨none,32*F⟩

theorem check_packed_refines {w : Nat} (x : Array (Word w)) (large : 12<2^w)
    (cap : Nat) (eq : cap=2^w) :
    (checkPackedAt x large cap eq).value=(packedAt x large cap eq).value.map viewOf ∧
    (checkPackedAt x large cap eq).bitOperations≤(packedAt x large cap eq).bitOperations := by
  unfold checkPackedAt packedAt
  by_cases backed : 16≤x.size
  · simp only [dif_pos backed]
    cases found : outputOfFields (readBlock x 16 0 (by omega)).value with
    | none => exact ⟨rfl,Nat.le_refl _⟩
    | some out =>
      by_cases gate : outputGate large cap eq out=true
      · simp only [if_pos gate]
        obtain ⟨value,cost⟩ := check_queries_refine x large cap eq (List.finRange 10) 16
        refine ⟨?_,Nat.add_le_add_left cost _⟩
        dsimp only
        rw [value]
        cases (queriesAt x large cap eq (List.finRange 10) 16).value <;> rfl
      · simp only [if_neg gate]
        exact ⟨rfl,Nat.le_refl _⟩
  · simp only [dif_neg backed]
    exact ⟨rfl,Nat.le_refl _⟩
end Ohlc.ParserRepair



