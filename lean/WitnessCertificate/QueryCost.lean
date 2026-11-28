import WitnessCertificate.CodecRoot
import WitnessCertificate.PoolCost
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Witness WitnessSchedule WitnessFinish MatrixStore

def flattenSlots {q : Nat} (ps : List (SlotPacket (q+1))) : BitWork (List (Word (q+1))) :=
  flatWork q (fun p => ⟨slotFields p,64*fee q⟩) ps

theorem flatten_slots_value {q : Nat} (ps : List (SlotPacket (q+1))) :
    (flattenSlots ps).value=ps.flatMap slotFields := by
  rw [flattenSlots,flat_work_value]

theorem flatten_slots_cost {q : Nat} (ps : List (SlotPacket (q+1))) :
    (flattenSlots ps).bitOperations≤(256*ps.length+4)*fee q := by
  exact flat_work_cost _ _ _ 64 22 (fun _ _ => Nat.le_refl _) (fun _ _ => Nat.le_refl _)

def queryWordsAtWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q) (count : Word q) :
    BitWork (List (Word (q+1))) :=
  let cells := poolWork H large sp dim a.handles
  let header := headerFields (headerAt large id a count)
  let flat := flattenSlots cells.value
  let joined := appendWork q header flat.value
  ⟨joined.value,cells.bitOperations+flat.bitOperations+joined.bitOperations+180*fee q⟩

theorem query_words_at_value {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q) (count : Word q) :
    (queryWordsAtWork H large sp dim id a count).value=queryWords (readQueryAt H large sp dim id a count) := by
  simp only [queryWordsAtWork,append_work_value,flatten_slots_value,pool_work_value,queryWords,readQueryAt]

theorem query_words_at_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q) (count : Word q) :
    (queryWordsAtWork H large sp dim id a count).bitOperations≤
      (900*(n+1)^2*(a.handles.current.dir.length.val+2)+350)*fee q := by
  let cells := poolWork H large sp dim a.handles
  let d := a.handles.current.dir.length.val+2
  have p := pool_work_cost H large sp dim a.handles
  have f := flatten_slots_cost cells.value
  have len : cells.value.length=d*(n*n) := by rw [pool_work_value,collect_pool_length]
  rw [len] at f
  dsimp only [queryWordsAtWork]
  rw [append_work_cost,header_fields_length]
  have small : d*(n*n)≤(n+1)^2*d := by
    have h : n*n≤(n+1)^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.mul_comm ((n+1)^2) d]
    exact Nat.mul_le_mul_left d h
  have scale := Nat.mul_le_mul_right (fee q) (Nat.mul_le_mul_left 256 small)
  have eq : (900:Nat)=600+256+44 := by decide
  rw [eq]
  change cells.bitOperations+(flattenSlots cells.value).bitOperations+124*fee q+180*fee q≤_
  change cells.bitOperations≤(600*(n+1)^2*d+20)*fee q at p
  change _≤((600+256+44)*(n+1)^2*d+350)*fee q
  simp only [Nat.add_mul,Nat.mul_assoc] at p f scale ⊢
  omega

def queryWordsWork {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q)
    (eq : (loadPrepared H a.handles.zero.boundary sp).value.count.val=n) :
    BitWork (List (Word (q+1))) :=
  let hdr := loadPrepared H a.handles.zero.boundary sp
  let out := queryWordsAtWork H large sp (n:=hdr.value.count.val) (eq.symm ▸ dim) id a hdr.value.count
  ⟨out.value,hdr.bitOperations+out.bitOperations+12*fee q⟩

theorem query_words_work_value {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q)
    (eq : (loadPrepared H a.handles.zero.boundary sp).value.count.val=n) :
    (queryWordsWork H large sp dim id a eq).value=queryWords (readQuery H large sp dim id a eq) := by
  simp only [queryWordsWork,query_words_at_value,readQuery]

theorem query_words_work_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (sp : 14<2^q)
    (dim : Dimension q n) (id : Fin 10) (a : QueryPacket q)
    (eq : (loadPrepared H a.handles.zero.boundary sp).value.count.val=n) :
    (queryWordsWork H large sp dim id a eq).bitOperations≤
      (900*(n+1)^2*(a.handles.current.dir.length.val+2)+406)*fee q := by
  subst n
  have h := query_words_at_cost H large sp dim id a (loadPrepared H a.handles.zero.boundary sp).value.count
  dsimp only [queryWordsWork]
  rw [load_prepared_cost]
  simp only [Nat.add_mul] at h ⊢
  omega

end Ohlc.WitnessCertificate
