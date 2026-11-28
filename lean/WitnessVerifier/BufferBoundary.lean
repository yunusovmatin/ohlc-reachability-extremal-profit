import WitnessCertificate
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
namespace Ohlc.WitnessVerifier
open Storage Bit Arena WitnessCertificate

theorem map_read_charge {w : Nat} {α : Type} (H : Heap w) (seg : Word w)
    (offset : α → Word w) (items : List α) :
    (mapWork w (fun a => readWord H seg (offset a)) items).bitOperations=
      (13*items.length+4)*fee w := by
  induction items with
  | nil => simp [mapWork]
  | cons a as ih =>
    simp only [mapWork,List.length_cons,readWord] at ih ⊢
    rw [ih]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

theorem live_read_charge {w : Nat} (H : Heap w) (buf : Buffer w)
    (live : buf.segment.val<H.next) (space : buf.length.val+2<2^w) :
    (readBuffer H buf).bitOperations=(25*buf.length.val+20)*fee w := by
  unfold readBuffer
  rw [dif_pos space,if_pos live]
  dsimp only
  rw [map_read_charge,enum_work_value,List.length_finRange]
  change (12*buf.length.val+4)*fee w+(13*buf.length.val+4)*fee w+12*fee w=_
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

theorem live_read_length {w : Nat} (H : Heap w) (buf : Buffer w)
    (live : buf.segment.val<H.next) (space : buf.length.val+2<2^w) :
    ∃ ws, (readBuffer H buf).value=some ws ∧ ws.length=buf.length.val := by
  unfold readBuffer
  rw [dif_pos space,if_pos live]
  dsimp only
  rw [map_work_value,enum_work_value]
  refine ⟨_,rfl,?_⟩
  simp only [List.length_map,List.length_finRange]

def emptyAllocation (w : Nat) (large : 12<2^w) : Action w (Buffer w) :=
  materialise large [] (by simp; omega)

/-- A legitimate segment with two header words and no payload. Its
    external descriptor has been forged to claim the largest payload
    that passes the preserved address-width check. -/
def forgedEmpty (w : Nat) (large : 12<2^w) : Buffer w :=
  ⟨(emptyAllocation w large).value.segment,⟨2^w-3,by omega⟩⟩

theorem forged_empty_extent (w : Nat) (large : 12<2^w) :
    (emptyAllocation w large).heap.allocatedWords=2 ∧
    (forgedEmpty w large).length.val+3=2^w := by
  have info := materialise_rep large [] (by simp; omega)
  exact ⟨info.2.2.1,by change 2^w-3+3=2^w; omega⟩

theorem forged_empty_read_cost (w : Nat) (large : 12<2^w) :
    (readBuffer (emptyAllocation w large).heap (forgedEmpty w large)).bitOperations=
      (25*(2^w-3)+20)*fee w := by
  have info := materialise_rep large [] (by simp; omega)
  apply live_read_charge
  · exact info.1.live
  · change 2^w-3+2<2^w
    omega

theorem forged_empty_returns_unallocated_words (w : Nat) (large : 12<2^w) :
    ∃ ws, (readBuffer (emptyAllocation w large).heap (forgedEmpty w large)).value=some ws ∧
      ws.length+3=2^w := by
  have info := materialise_rep large [] (by simp; omega)
  obtain ⟨ws,read,len⟩ := live_read_length _ (forgedEmpty w large) info.1.live
    (by change 2^w-3+2<2^w; omega)
  exact ⟨ws,read,by rw [len]; exact (forged_empty_extent w large).2⟩

theorem forged_empty_exponential_lower (w : Nat) (large : 12<2^w) :
    2^w≤(readBuffer (emptyAllocation w large).heap (forgedEmpty w large)).bitOperations := by
  rw [forged_empty_read_cost]
  have grow : 2^w≤25*(2^w-3)+20 := by omega
  exact Nat.le_trans grow (Nat.le_mul_of_pos_right _ (by unfold fee; exact Nat.mul_pos (by decide) (Nat.pow_pos (by omega))))

/-- Availability is deliberately independent of the mathematical word
    contents. The preserved reader observes only liveness and contents. -/
def relabelWords {w : Nat} (H : Heap w) (available : Nat) : Heap w :=
  ⟨H.next,available,H.memory⟩

theorem read_ignores_allocation {w : Nat} (H : Heap w) (buf : Buffer w) (available : Nat) :
    readBuffer (relabelWords H available) buf=readBuffer H buf := rfl

attribute [local irreducible] emit actualImage verify

theorem verify_ignores_allocation (I : Instance) (b : Nat) (fit : InputFits I b)
    (H : Heap (globalWidth I b+1)) (buf : Buffer (globalWidth I b+1)) (available : Nat) :
    verifyBuffer I b fit (relabelWords H available) buf=verifyBuffer I b fit H buf := by
  unfold verifyBuffer
  rw [read_ignores_allocation]

theorem accepted_despite_short_allocation (I : Instance) (b : Nat) (fit : InputFits I b) :
    ∃ (H : Heap (globalWidth I b+1)) (buf : Buffer (globalWidth I b+1)),
      H.allocatedWords=2 ∧ H.next=2 ∧ H.allocatedWords<buf.length.val+2 ∧
      verifyBuffer I b fit H buf=true := by
  let e := emit I b fit
  let ws := certificateWords (actualImage I b fit)
  have rep : BufferRep e.buffer.heap e.buffer.value ws := (emit_buffer I b fit).1
  have positive : 0<ws.length := by
    change 0<(outputFields (actualImage I b fit).output++
      ((actualImage I b fit).queries).flatMap queryWords).length
    rw [List.length_append,output_fields_length]
    omega
  refine ⟨relabelWords e.buffer.heap 2,e.buffer.value,rfl,(emit_buffer I b fit).2.1,?_,?_⟩
  · change 2<e.buffer.value.length.val+2
    rw [rep.length]
    omega
  · exact (verify_ignores_allocation I b fit e.buffer.heap e.buffer.value 2).trans
      (emitted_certificate_accepted I b fit)

/-- The raw heap specification and mandatory rejection of physically
    insufficient buffers cannot both be required on all heap values. -/
theorem no_universal_short_rejecting_refinement (I : Instance) (b : Nat) (fit : InputFits I b) :
    ¬ ∃ f : Heap (globalWidth I b+1) → Buffer (globalWidth I b+1) → Bool,
      (∀ H buf, f H buf=verifyBuffer I b fit H buf) ∧
      (∀ H buf, H.allocatedWords<buf.length.val+2 → f H buf=false) := by
  intro h
  obtain ⟨f,exactness,reject⟩ := h
  obtain ⟨H,buf,_,_,short,accepted⟩ := accepted_despite_short_allocation I b fit
  have value := (exactness H buf).trans accepted
  rw [reject H buf short] at value
  cases value

end Ohlc.WitnessVerifier

