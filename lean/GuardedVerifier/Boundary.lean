import WitnessVerifier
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.GuardedVerifier
open Storage Bit Arena WitnessCertificate

/-- The supplied word array is the allocation. Its size is transport metadata
    supplied by the array representation, independent of the wire descriptor.
    This interface supplies a single segment, numbered one. -/
structure External (w : Nat) where
  words : Array (Word w)
  claim : Buffer w

def BoundaryOK {w : Nat} (x : External w) : Prop :=
  x.claim.segment.val=1 ∧ x.claim.length.val=x.words.size ∧ x.claim.length.val+2<2^w

instance {w : Nat} (x : External w) : Decidable (BoundaryOK x) := by
  unfold BoundaryOK
  infer_instance

def guarded {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) : Bool :=
  if BoundaryOK x then verifyPacked I b fit x.words.toList else false

theorem guard_rejects_malformed {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : ¬ BoundaryOK x) : guarded fit x=false := by
  simp only [guarded,if_neg bad]

theorem guard_rejects_extent_mismatch {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (bad : x.claim.length.val≠x.words.size) :
    guarded fit x=false := guard_rejects_malformed fit x (fun ok => bad ok.2.1)

/-- Transport agreement can use any physical allocation whose backed words
    are exactly the supplied array. Availability is set by that array. -/
theorem guarded_matches_backed {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (H : Heap (globalWidth I b+1))
    (boundary : BoundaryOK x) (rep : BufferRep H x.claim x.words.toList) :
    guarded fit x=verifyBuffer I b fit H x.claim := by
  simp only [guarded,if_pos boundary,←verify_packed_buffer_exact]
  unfold verifyPackedBuffer
  rw [read_buffer_exact _ _ _ rep]

theorem guarded_accept_implies_packed {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : guarded fit x=true) :
    BoundaryOK x ∧ verifyPacked I b fit x.words.toList=true := by
  by_cases h : BoundaryOK x
  · exact ⟨h,by simpa only [guarded,if_pos h] using pass⟩
  · simp [guarded,h] at pass

theorem guarded_accept_implies_bitstream {I : Instance} {b : Nat} (fit : InputFits I b)
    (x : External (globalWidth I b+1)) (pass : guarded fit x=true) :
    verify I b fit (wordStream x.words.toList)=true :=
  (verify_packed_exact I b fit _).symm.trans (guarded_accept_implies_packed fit x pass).2

theorem guarded_forged_empty {I : Instance} {b : Nat} (fit : InputFits I b) :
    guarded fit ⟨#[],WitnessVerifier.forgedEmpty (globalWidth I b+1)
      (widened_large (global_large I b))⟩=false := by
  apply guard_rejects_extent_mismatch
  have h := (WitnessVerifier.forged_empty_extent (globalWidth I b+1)
    (widened_large (global_large I b))).2
  change (WitnessVerifier.forgedEmpty _ _).length.val≠0
  have positive := widened_large (global_large I b)
  omega

theorem guarded_truncation {I : Instance} {b : Nat} (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) (room : ws.length+3<2^(globalWidth I b+1)) :
    guarded fit ⟨ws.toArray,WitnessVerifier.extendedDescriptor
      (widened_large (global_large I b)) ws room⟩=false := by
  apply guard_rejects_extent_mismatch
  change ws.length+1≠ws.toArray.size
  rw [List.size_toArray]
  omega

end Ohlc.GuardedVerifier

