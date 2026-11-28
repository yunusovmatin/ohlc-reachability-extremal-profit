import StoredKeys.Trace
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore

theorem query_uses_physical_words {w : Nat} (large : 12<2^w) (id : Fin 10)
    (words rest : List (Word w)) (a : QueryImage w)
    (accepted : takePackedQuery large id words=some (a,rest)) :
    22*a.cells.length≤words.length := by
  unfold takePackedQuery at accepted
  cases f : (takeBlock 15 words).value with
  | none => simp [f] at accepted
  | some p =>
    rcases p with ⟨front,tail⟩
    rw [f] at accepted
    dsimp only at accepted
    cases hdr : headerOfFields front with
    | none => simp [hdr] at accepted
    | some h =>
      by_cases ok : HeaderOK large id h
      · simp only [hdr,if_pos ok] at accepted
        cases e : takePackedSlots ((h.stages.val+2)*(h.dimension.val*h.dimension.val)) tail with
        | none => simp [e] at accepted
        | some p =>
          rcases p with ⟨slots,suffix⟩
          rw [e] at accepted
          dsimp only at accepted
          split at accepted
          · have same := congrArg Prod.fst (Option.some.inj accepted)
            obtain ⟨len,count⟩ := slots_span _ tail suffix slots e
            have physical := block_tail_bound 15 words front tail f
            change (⟨h,slots⟩ : QueryImage w)=a at same
            subst a
            dsimp only
            omega
          · cases accepted
      · simp [hdr,ok] at accepted

end Ohlc.StoredKeys

