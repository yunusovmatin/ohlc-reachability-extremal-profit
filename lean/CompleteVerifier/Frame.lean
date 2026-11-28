import StoredNodes
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.CompleteVerifier
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes

theorem query_header_facts {w : Nat} (large : 12<2^w) (id : Fin 10)
    (words rest : List (Word w)) (a : QueryImage w)
    (ok : takePackedQuery large id words=some (a,rest)) :
    HeaderOK large id a.hdr ∧ a.cells.length=headerCount a.hdr := by
  unfold takePackedQuery at ok
  cases block : (takeBlock 15 words).value with
  | none => simp [block] at ok
  | some p =>
    rcases p with ⟨front,tail⟩
    rw [block] at ok
    dsimp only at ok
    cases parsed : headerOfFields front with
    | none => simp [parsed] at ok
    | some h =>
      by_cases good : HeaderOK large id h
      · simp only [parsed,if_pos good] at ok
        cases slots : takePackedSlots ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => simp [slots] at ok
        | some p =>
          rcases p with ⟨nodes,left⟩
          rw [slots] at ok
          dsimp only at ok
          split at ok
          · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
            exact ⟨good,(slots_span _ tail left nodes slots).1⟩
          · cases ok
      · simp [parsed,good] at ok

def advance {w : Nat} (base : Nat) (h : QueryHeader w) : Nat :=
  base+15+22*headerCount h

theorem query_drop {w : Nat} (large : 12<2^w) (id : Fin 10)
    (words rest : List (Word w)) (base : Nat) (a : QueryImage w)
    (ok : takePackedQuery large id (words.drop base)=some (a,rest)) :
    words.drop (advance base a.hdr)=rest := by
  have h := (query_header_facts large id _ rest a ok).2
  have fields := packed_query_payload large id _ rest a ok
  have len : (headerFields a.hdr++a.cells.flatMap slotFields).length=15+22*headerCount a.hdr := by
    rw [List.length_append,header_fields_length,payload_length,h]
  unfold advance
  rw [Nat.add_assoc,←List.drop_drop,fields,←len]
  simp

inductive Frame {w : Nat} (large : 12<2^w) (words : List (Word w)) :
    Nat → List (Fin 10) → List (QueryImage w) → Prop where
  | done (base : Nat) (endAt : words.drop base=[]) : Frame large words base [] []
  | step (base : Nat) (id : Fin 10) (ids : List (Fin 10)) (a : QueryImage w)
      (as : List (QueryImage w)) (rest : List (Word w))
      (parsed : takePackedQuery large id (words.drop base)=some (a,rest))
      (tail : Frame large words (advance base a.hdr) ids as) :
      Frame large words base (id::ids) (a::as)

theorem queries_frame {w : Nat} (large : 12<2^w) (words : List (Word w))
    (base : Nat) (ids : List (Fin 10)) (qs : List (QueryImage w))
    (parsed : takePackedQueries large ids (words.drop base)=some (qs,[])) :
    Frame large words base ids qs := by
  induction ids generalizing qs base with
  | nil =>
    change some ([],words.drop base)=some (qs,[]) at parsed
    obtain ⟨rfl,h⟩ := Prod.mk.inj (Option.some.inj parsed)
    exact .done base h
  | cons i ids ih =>
    rw [takePackedQueries] at parsed
    cases h : takePackedQuery large i (words.drop base) with
    | none => simp [h] at parsed
    | some p =>
      rcases p with ⟨a,rest⟩
      rw [h] at parsed
      dsimp only at parsed
      cases next : takePackedQueries large ids rest with
      | none => simp [next] at parsed
      | some p =>
        rcases p with ⟨as,left⟩
        have eq : (a::as,left)=(qs,[]) := by
          simpa only [next,Option.map_some,Option.some.injEq] using parsed
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
        exact .step base i ids a as rest h (ih (advance base a.hdr) as (by rwa [query_drop large i words rest base a h]))

theorem packed_frame {w : Nat} (large : 12<2^w) (words : List (Word w)) (img : CertificateImage w)
    (parsed : parsePacked large words=some img) :
    Frame large words 16 (List.finRange 10) img.queries := by
  unfold parsePacked at parsed
  cases h : (takeBlock 16 words).value with
  | none => simp [h] at parsed
  | some p =>
    rcases p with ⟨pre,tail⟩
    rw [h] at parsed
    dsimp only at parsed
    cases out : outputOfFields pre with
    | none => simp [out] at parsed
    | some o =>
      by_cases good : OutputOK large o
      · simp only [out,if_pos good] at parsed
        cases qs : takePackedQueries large (List.finRange 10) tail with
        | none => simp [qs] at parsed
        | some p =>
          rcases p with ⟨as,rest⟩
          cases rest with
          | nil =>
            have imgEq : (⟨o,as⟩ : CertificateImage w)=img := by
              exact Option.some.inj (by simpa only [qs] using parsed)
            subst img
            obtain ⟨len,same⟩ := take_block_split 16 words pre tail h
            apply queries_frame
            rw [same,←len]
            simpa using qs
          | cons x xs => simp [qs] at parsed
      · simp [out,good] at parsed

theorem guarded_parse_good {I : Instance} {b : Nat} (x : External (globalWidth I b+1))
    (img : CertificateImage (globalWidth I b+1)) (ok : (guardedParse x).value=some img) :
    BoundaryOK x ∧ parsePacked (widened_large (global_large I b)) x.words.toList=some img ∧
    Frame (widened_large (global_large I b)) x.words.toList 16 (List.finRange 10) img.queries := by
  by_cases valid : BoundaryOK x
  · have e := ok
    simp only [guardedParse,read_external_good _ valid,parse_work_value] at e
    exact ⟨valid,e,packed_frame _ _ img e⟩
  · rw [(guarded_parse_rejected_charge x valid).1] at ok
    cases ok

end Ohlc.CompleteVerifier

