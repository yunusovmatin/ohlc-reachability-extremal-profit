import WitnessVerifier.Truncation
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
namespace Ohlc.WitnessVerifier
open Storage Bit Arena WitnessCertificate

theorem block_suffix {w : Nat} (k : Nat) (ws extra hd tl : List (Word w))
    (ok : (takeBlock k ws).value=some (hd,tl)) :
    (takeBlock k (ws++extra)).value=some (hd,tl++extra) := by
  obtain ⟨len,whole⟩ := take_block_split k ws hd tl ok
  subst ws
  rw [←len,List.append_assoc]
  clear ok len
  induction hd with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.length_cons,List.cons_append,takeBlock,ih]
    rfl

theorem slots_suffix {w : Nat} (k : Nat) (ws extra : List (Word w))
    (nodes : List (SlotPacket w)) (tl : List (Word w))
    (ok : takePackedSlots k ws=some (nodes,tl)) :
    takePackedSlots k (ws++extra)=some (nodes,tl++extra) := by
  induction k generalizing ws nodes tl with
  | zero =>
    change some ([],ws)=some (nodes,tl) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | succ k ih =>
    rw [takePackedSlots] at ok ⊢
    cases h : (takeBlock 22 ws).value with
    | none => simp [h] at ok
    | some p =>
      rcases p with ⟨front,tail⟩
      rw [block_suffix 22 ws extra front tail h]
      rw [h] at ok
      dsimp only at ok ⊢
      cases g : slotOfFields front with
      | none => simp [g] at ok
      | some s =>
        cases e : takePackedSlots k tail with
        | none => simp [g,e] at ok
        | some x =>
          rcases x with ⟨xs,ys⟩
          simp only [g,e,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
          obtain ⟨rfl,rfl⟩ := ok
          rw [ih tail xs ys e]
          rfl

theorem packed_query_suffix {w : Nat} (large : 12<2^w) (id : Fin 10)
    (ws extra tl : List (Word w)) (p : QueryImage w)
    (ok : takePackedQuery large id ws=some (p,tl)) :
    takePackedQuery large id (ws++extra)=some (p,tl++extra) := by
  unfold takePackedQuery at ok ⊢
  cases h : (takeBlock 15 ws).value with
  | none => simp [h] at ok
  | some pair =>
    rcases pair with ⟨front,tail⟩
    rw [block_suffix 15 ws extra front tail h]
    rw [h] at ok
    dsimp only at ok ⊢
    cases head : headerOfFields front with
    | none => simp [head] at ok
    | some hdr =>
      by_cases good : HeaderOK large id hdr
      · simp only [head,if_pos good] at ok ⊢
        let k := (hdr.stages.val+2)*(hdr.dimension.val*hdr.dimension.val)
        cases e : takePackedSlots k tail with
        | none =>
          change (match takePackedSlots k tail with
            | none => none
            | some (nodes,rest) => if (decodeCells large hdr.dimension.val hdr.stages.val nodes).isSome
                then some (⟨hdr,nodes⟩,rest) else none)=some (p,tl) at ok
          simp [e] at ok
        | some x =>
          rcases x with ⟨cells,rest⟩
          change (match takePackedSlots k tail with
            | none => none
            | some (nodes,rest) => if (decodeCells large hdr.dimension.val hdr.stages.val nodes).isSome
                then some (⟨hdr,nodes⟩,rest) else none)=some (p,tl) at ok
          change (match takePackedSlots k (tail++extra) with
            | none => none
            | some (nodes,rest) => if (decodeCells large hdr.dimension.val hdr.stages.val nodes).isSome
                then some (⟨hdr,nodes⟩,rest) else none)=some (p,tl++extra)
          rw [e] at ok
          rw [slots_suffix k tail extra cells rest e]
          dsimp only at ok ⊢
          split at ok
          · rename_i yes
            obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
            exact if_pos yes
          · cases ok
      · simp [head,good] at ok

theorem packed_queries_suffix {w : Nat} (large : 12<2^w) (ids : List (Fin 10))
    (ws extra tl : List (Word w)) (ps : List (QueryImage w))
    (ok : takePackedQueries large ids ws=some (ps,tl)) :
    takePackedQueries large ids (ws++extra)=some (ps,tl++extra) := by
  induction ids generalizing ws ps tl with
  | nil =>
    change some ([],ws)=some (ps,tl) at ok
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ok)
    rfl
  | cons i ids ih =>
    rw [takePackedQueries] at ok ⊢
    cases e : takePackedQuery large i ws with
    | none => simp [e] at ok
    | some pair =>
      rcases pair with ⟨p,tail⟩
      rw [packed_query_suffix large i ws extra tail p e]
      rw [e] at ok
      dsimp only at ok ⊢
      cases f : takePackedQueries large ids tail with
      | none => simp [f] at ok
      | some x =>
        rcases x with ⟨qs,rest⟩
        simp only [f,Option.map_some,Option.some.injEq,Prod.mk.injEq] at ok
        obtain ⟨rfl,rfl⟩ := ok
        rw [ih tail rest qs f]
        rfl

theorem strict_packed_suffix {w : Nat} (large : 12<2^w) (ws : List (Word w))
    (img : CertificateImage w) (ok : parsePacked large ws=some img)
    (x : Word w) (xs : List (Word w)) :
    parsePacked large (ws++x::xs)=none := by
  unfold parsePacked at ok ⊢
  cases e : (takeBlock 16 ws).value with
  | none => simp [e] at ok
  | some pair =>
    rcases pair with ⟨front,tail⟩
    rw [block_suffix 16 ws (x::xs) front tail e]
    rw [e] at ok
    dsimp only at ok ⊢
    cases h : outputOfFields front with
    | none => simp [h] at ok
    | some p =>
      by_cases good : OutputOK large p
      · simp only [h,if_pos good] at ok ⊢
        cases f : takePackedQueries large (List.finRange 10) tail with
        | none => simp [f] at ok
        | some q =>
          rcases q with ⟨qs,rest⟩
          cases rest with
          | nil =>
            rw [packed_queries_suffix large (List.finRange 10) tail (x::xs) [] qs f]
            rfl
          | cons a as => simp [f] at ok
      · simp [h,good] at ok

theorem authentic_truncation_rejects {I : Instance} {b : Nat} (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) (x : Word (globalWidth I b+1))
    (accepted : verifyPacked I b fit (ws++[x])=true) :
    verifyPacked I b fit ws=false := by
  let large := widened_large (global_large I b)
  unfold verifyPacked at accepted ⊢
  dsimp only at accepted ⊢
  cases e : parsePacked large ws with
  | none => rfl
  | some p =>
    have bad := strict_packed_suffix large ws p e x []
    change parsePacked (widened_large (global_large I b)) (ws++[x])=none at bad
    rw [bad] at accepted
    cases accepted

theorem truthful_buffer_truncation {I : Instance} {b : Nat} (fit : InputFits I b)
    (ws : List (Word (globalWidth I b+1))) (room : ws.length+2<2^(globalWidth I b+1))
    (x : Word (globalWidth I b+1))
    (ok : verify I b fit (wordStream (ws++[x]))=true) :
    let a := materialise (widened_large (global_large I b)) ws room
    verifyBuffer I b fit a.heap a.value=false := by
  dsimp only
  rw [←verify_packed_buffer_exact I b fit]
  unfold verifyPackedBuffer
  rw [read_buffer_exact _ _ _ (materialise_rep (widened_large (global_large I b)) ws room).1]
  exact authentic_truncation_rejects fit ws x ((verify_packed_exact I b fit _).trans ok)

theorem physical_truncation_changes_acceptance :
    ∃ (ws : List (Word flatWidth)) (room : ws.length+3<2^flatWidth),
      let large := widened_large (global_large flatInstance 4)
      let a := materialise large ws (show ws.length+2<2^flatWidth by omega)
      let forged := extendedDescriptor large ws room
      a.heap.allocatedWords=ws.length+2 ∧ a.heap.allocatedWords<forged.length.val+2 ∧
      verifyBuffer flatInstance 4 flat_fits a.heap a.value=false ∧
      verifyBuffer flatInstance 4 flat_fits a.heap forged=true := by
  obtain ⟨ws,last⟩ := zero_suffix_words
  have cap := zero_suffix_room
  rw [last,List.length_append,List.length_singleton] at cap
  have pass := zero_suffix_accept
  unfold serialize at pass
  rw [last] at pass
  have room : ws.length+3<2^flatWidth := by omega
  obtain ⟨size,short,forged⟩ := verify_truncated_zero flat_fits ws room pass
  have prefixRoom : ws.length+2<2^flatWidth := by omega
  exact ⟨ws,room,size,short,truthful_buffer_truncation flat_fits ws prefixRoom (zeroWord _) pass,forged⟩

/-- This contradiction needs only a heap built by the original allocator. -/
theorem no_short_rejecting_refinement_on_materialised_buffers :
    ¬ ∃ f : Heap flatWidth → Buffer flatWidth → Bool,
      ∀ (ws : List (Word flatWidth)) (room : ws.length+2<2^flatWidth) (buf : Buffer flatWidth),
        let a := materialise (widened_large (global_large flatInstance 4)) ws room
        f a.heap buf=verifyBuffer flatInstance 4 flat_fits a.heap buf ∧
          (a.heap.allocatedWords<buf.length.val+2 → f a.heap buf=false) := by
  intro claim
  obtain ⟨f,property⟩ := claim
  obtain ⟨ws,room,_,short,_,yes⟩ := physical_truncation_changes_acceptance
  have prefixRoom : ws.length+2<2^flatWidth := by omega
  obtain ⟨exactness,reject⟩ := property ws prefixRoom
    (extendedDescriptor (widened_large (global_large flatInstance 4)) ws room)
  have contradiction := (exactness.trans yes).symm.trans (reject short)
  cases contradiction

theorem packed_truncation_changes_acceptance :
    ∃ (ws : List (Word flatWidth)) (room : ws.length+3<2^flatWidth),
      let large := widened_large (global_large flatInstance 4)
      let a := materialise large ws (show ws.length+2<2^flatWidth by omega)
      let forged := extendedDescriptor large ws room
      a.heap.allocatedWords=ws.length+2 ∧ a.heap.allocatedWords<forged.length.val+2 ∧
      verifyPackedBuffer flatInstance 4 flat_fits a.heap a.value=false ∧
      verifyPackedBuffer flatInstance 4 flat_fits a.heap forged=true := by
  simpa only [verify_packed_buffer_exact] using physical_truncation_changes_acceptance

end Ohlc.WitnessVerifier