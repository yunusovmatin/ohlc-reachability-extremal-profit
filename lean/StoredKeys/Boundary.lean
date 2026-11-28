import StoredKeys.Header
import StoredKeys.Physical
import StoredKeys.Bounds
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 500000
namespace Ohlc.StoredKeys
open Storage Bit Arena Weighted RankedStore Witness WitnessCertificate GuardedVerifier NodePass Efficient MatrixStore StoredPreparation
attribute [local irreducible] Bridge.vertices actualOrder StoredPreparation.prepare

theorem parsed_extent {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10) (a : QueryImage w)
    (shape : QueryShape I large id a) :
    a.cells.length=extent (Bridge.vertices I).length a.hdr.stages.val := by
  have h := shape.2.2.2
  rw [shape.2.1] at h
  exact h

theorem finite_stream {w n q : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (rs : Vector Nat n)
    (rep : IndexRep H large dim ptr (sortRank (fun i : Fin n => rs[i]) (List.finRange n))) (pos : 0<n)
    (count d : Word w) (same : count.val=n) (wire : 12<2^w)
    (space : extent n d.val<2^parserWidth w) (p : Nat) (length : extent n d.val=p) :
    let step := headerStep H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos count d same wire space
    let last : Cursor w := ⟨p,length ▸ space⟩
    ∃ cost, Emits step d.val (zeroWord (parserWidth w))
        (keysWork (parserWidth w) rs d.val).value last cost ∧
      (keysWork (parserWidth w) rs d.val).value.length=p ∧
      cost≤p*(14*n*fee q+96*fee (parserWidth w))+32*fee (parserWidth w) := by
  dsimp only
  subst p
  rw [header_step_exact]
  obtain ⟨cost,run,bound⟩ := stream_exact H large dim ptr rs rep pos d (same ▸ count.isLt) wire space
  refine ⟨cost,run,?_,bound⟩
  rw [keys_work_value,keys_for_length]
  rfl

theorem key_labels (I : Instance) :
    (fun i : Bridge.Index I => (labels (zeroRank I))[i])=zeroRank I := by
  funext i
  simp [labels]

theorem finite_stream_rank {w n q : Nat} (H : Heap q) (large : 12<2^q) (dim : Dimension q n)
    (ptr : Word q) (r : Fin n → Nat)
    (rep : IndexRep H large dim ptr (sortRank r (List.finRange n))) (pos : 0<n)
    (count d : Word w) (same : count.val=n) (wire : 12<2^w)
    (space : extent n d.val<2^parserWidth w) (p : Nat) (length : extent n d.val=p) :
    let step := headerStep H large dim ptr ⟨_,by simp [sort_length],rep⟩ pos count d same wire space
    let last : Cursor w := ⟨p,length ▸ space⟩
    ∃ cost, Emits step d.val (zeroWord (parserWidth w)) (keysFor r d.val) last cost ∧
      (keysFor r d.val).length=p ∧
      cost≤p*(14*n*fee q+96*fee (parserWidth w))+32*fee (parserWidth w) := by
  dsimp only
  subst p
  rw [header_step_exact]
  obtain ⟨cost,run,bound⟩ := stream_suffix H large dim ptr r rep pos d (same ▸ count.isLt) wire space
    (zeroWord (parserWidth w)) (Nat.zero_le _)
  simp only [zeroWord,Fin.val_mk,List.drop_zero,Nat.sub_zero] at run bound
  exact ⟨cost,run,keys_for_length r _,bound⟩

theorem actual_keys_value (I : Instance) (w d : Nat) :
    (keysWork w (labels (zeroRank I)) d).value=keysFor (zeroRank I) d := by
  rw [keys_work_value,key_labels I]

theorem actual_stream_spec (I : Instance) (b : Nat) (fit : InputFits I b) (id : Fin 10)
    (a : QueryImage (globalWidth I b+1)) (shape : QueryShape I (widened_large (global_large I b)) id a) :
    let out := actualOrder I b fit (TenStore.componentAt id) (TenStore.signAt id)
    let n := (Bridge.vertices I).length
    let dim := global_dimension I b n (CanonicalArena.canonical_size I)
    let valid : Valid out.heap (global_large I b) dim out.value n := ⟨_,by rw [sort_length,List.length_finRange],
      actual_sorted_zero I b fit (TenStore.componentAt id) (TenStore.signAt id)⟩
    let w := globalWidth I b+1
    let step := headerStep out.heap (global_large I b) dim out.value valid
      (Nat.zero_lt_of_lt (Bridge.sourceIndex I).isLt) a.hdr.dimension a.hdr.stages shape.2.1
      (widened_large (global_large I b)) (parsed_capacity a n shape.2.1)
    let last : Cursor w := ⟨a.cells.length,(parsed_extent I _ id a shape).symm ▸ parsed_capacity a n shape.2.1⟩
    let keys := (keysWork (parserWidth w) (labels (zeroRank I)) a.hdr.stages.val).value
    ∃ cost, Emits step a.hdr.stages.val (zeroWord (parserWidth w)) keys last cost ∧
      keys.length=a.cells.length ∧
      cost≤a.cells.length*(14*n*fee (globalWidth I b)+96*fee (parserWidth w))+32*fee (parserWidth w) := by
  dsimp only
  rw [actual_keys_value]
  let out := actualOrder I b fit (TenStore.componentAt id) (TenStore.signAt id)
  let n := (Bridge.vertices I).length
  let dim := global_dimension I b n (CanonicalArena.canonical_size I)
  exact finite_stream_rank out.heap (global_large I b) dim out.value (zeroRank I)
    (actual_sorted_zero I b fit (TenStore.componentAt id) (TenStore.signAt id))
    (Nat.zero_lt_of_lt (Bridge.sourceIndex I).isLt) a.hdr.dimension a.hdr.stages shape.2.1
    (widened_large (global_large I b)) (parsed_capacity a n shape.2.1) a.cells.length
    (parsed_extent I _ id a shape).symm

end Ohlc.StoredKeys

