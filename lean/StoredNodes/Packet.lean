import StoredNodes.Pool
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys

def fieldOffset {w p : Nat} (space : 22*p+2<2^w) (i : Fin p) (j : Fin 22) : Word w :=
  ⟨22*i.val+j.val+2,by have a:=i.isLt; have b:=j.isLt; omega⟩

def readField {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (i : Fin p) (j : Fin 22) : BitWork (Word w) :=
  let data := readWord H ptr (fieldOffset space i j)
  ⟨data.value,data.bitOperations+8*fee w⟩

def readPacket {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (i : Fin p) : BitWork (Option (SlotPacket w)) :=
  let fields := mapWork w (readField H ptr space i) (List.finRange 22)
  ⟨slotOfFields fields.value,fields.bitOperations+600*fee w⟩

theorem read_packet_value {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (packets : List (SlotPacket w)) (len : packets.length=p)
    (rep : WirePool H ptr p space (packets.flatMap slotFields)) (i : Fin p) :
    (readPacket H ptr space i).value=some (packets[i.val]'(by have h:=i.isLt;omega)) := by
  let k : SlotPacket w := packets[i.val]'(by have h:=i.isLt;omega)
  have eq : (List.finRange 22).map (fun j => (readField H ptr space i j).value)=slotFields k := by
    apply List.ext_getElem
    · simp [slot_fields_length]
    · intro j jl jr
      have small : j<22 := by simpa using jr
      rw [List.getElem_map,List.getElem_finRange]
      let f : Fin (22*p) := ⟨22*i.val+j,by have h:=i.isLt;omega⟩
      change H.memory ptr ⟨f.val+2,by have h:=f.isLt;omega⟩=(slotFields k)[j]
      rw [rep.contents f]
      have point := flat_get_fixed packets slotFields 22 (fun t _=>slot_fields_length t)
        i.val (show i.val<packets.length from len.symm ▸ i.isLt) j small
      change (packets.flatMap slotFields)[i.val*22+j]?=(slotFields k)[j]? at point
      rw [Nat.mul_comm i.val 22] at point
      change (packets.flatMap slotFields)[f.val]?=(slotFields k)[j]? at point
      rw [List.getElem?_eq_getElem (by rw [rep.fields_len];exact f.isLt),
        List.getElem?_eq_getElem jr,Option.some.injEq] at point
      exact point
  simp only [readPacket,map_work_value,eq,slot_fields_roundtrip,k]

theorem read_packet_cost {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (i : Fin p) : (readPacket H ptr space i).bitOperations≤1066*fee w := by
  have cost := map_work_cost w (readField H ptr space i) (List.finRange 22) 9
    (fun _ _ => by simp only [readField,readWord];omega)
  rw [List.length_finRange] at cost
  change (mapWork w (readField H ptr space i) (List.finRange 22)).bitOperations≤466*fee w at cost
  change (mapWork w (readField H ptr space i) (List.finRange 22)).bitOperations+600*fee w≤_
  omega

theorem decode_cells_point {w n d : Nat} (large : 12<2^w) (ps : List (SlotPacket w))
    (cells : List (Cell n)) (ok : decodeCells large n d ps=some cells) (i : Nat)
    (valid : i<ps.length) :
    decodeSlot large n d ps[i]=cells[i]? := by
  induction ps generalizing cells i with
  | nil => simp at valid
  | cons head tail ih =>
    cases h : decodeSlot large n d head with
    | none => simp [decodeCells,h] at ok
    | some a =>
      cases t : decodeCells large n d tail with
      | none => simp [decodeCells,h,t] at ok
      | some bs =>
        have out := Option.some.inj (show some (a::bs)=some cells by simpa only
          [decodeCells,h,t,Option.map_some] using ok)
        subst cells
        cases i with
        | zero => simpa only [List.getElem_cons_zero,List.getElem?_cons_zero] using h
        | succ i => simpa only [List.getElem_cons_succ,List.getElem?_cons_succ] using (ih bs t i (by simpa using valid))

end Ohlc.StoredNodes

