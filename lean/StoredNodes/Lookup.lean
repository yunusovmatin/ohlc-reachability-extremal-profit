import StoredNodes.Decode
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys NodePass

def loadCell {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (n d : Nat) (i : Nat) : BitWork (Option (Cell n)) :=
  if h : i<p then
    let packet := readPacket H ptr space ⟨i,h⟩
    let bound := doubleWork (w+2) w 1 0
    let ans := packet.value.bind
      (decodeBound large bound.value (by rw [double_value,Nat.one_mul]) n d)
    ⟨ans,packet.bitOperations+bound.bitOperations+2048*fee (w+2)⟩
  else ⟨none,16*fee (w+2)⟩

theorem load_cell_exact {w p n d : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (packets : List (SlotPacket w)) (len : packets.length=p)
    (rep : WirePool H ptr p space (packets.flatMap slotFields)) (cells : List (Cell n))
    (decoded : decodeCells large n d packets=some cells) (i : Nat) :
    (loadCell H ptr space large n d i).value=cells[i]? := by
  obtain ⟨size,_⟩ := decoded_pool_fields large packets cells decoded
  by_cases h : i<p
  · simp only [loadCell,dif_pos h]
    rw [read_packet_value H ptr space packets len rep ⟨i,h⟩,Option.some_bind,decode_bound_exact]
    exact decode_cells_point large packets cells decoded i (by omega)
  · simp only [loadCell,dif_neg h]
    exact (List.getElem?_eq_none (by omega)).symm

theorem load_cell_cost {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (n d i : Nat) :
    (loadCell H ptr space large n d i).bitOperations≤(8*w+3122)*fee (w+2) := by
  unfold loadCell
  split
  · rename_i h
    dsimp only
    rw [double_cost,Nat.zero_add]
    have wmono : fee w≤fee (w+2) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    have r := Nat.le_trans (read_packet_cost H ptr space ⟨i,h⟩) (Nat.mul_le_mul_left _ wmono)
    simp only [Nat.add_mul] at r ⊢
    omega
  · dsimp only
    exact Nat.mul_le_mul_right _ (by omega)

def poolLookup {w p n : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (d : Nat) (k : Ref n) : BitWork (Option (Cell n)) :=
  if InStages d k then
    let cell := loadCell H ptr space large n d (cellIndex d k)
    ⟨cell.value,cell.bitOperations+128*fee (parserWidth w)⟩
  else ⟨none,128*fee (parserWidth w)⟩

theorem pool_lookup_exact {w p n d : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (packets : List (SlotPacket w)) (len : packets.length=p)
    (rep : WirePool H ptr p space (packets.flatMap slotFields)) (cells : List (Cell n))
    (decoded : decodeCells large n d packets=some cells) (key : Ref n) :
    (poolLookup H ptr space large d key).value=decodedLookup d cells key := by
  by_cases good : InStages d key
  · simp only [poolLookup,decodedLookup,if_pos good,load_cell_exact H ptr space large packets len rep cells decoded]
  · simp only [poolLookup,decodedLookup,if_neg good]

theorem pool_lookup_cost {w p n : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (large : 12<2^w) (d : Nat) (k : Ref n) :
    (poolLookup H ptr space large d k).bitOperations≤(8*w+3250)*fee (parserWidth w) := by
  unfold poolLookup
  split
  · dsimp only
    have wmono : fee (w+2)≤fee (parserWidth w) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold parserWidth;omega) 2)
    have cost := Nat.le_trans (load_cell_cost H ptr space large n d (cellIndex d k))
      (Nat.mul_le_mul_left _ wmono)
    simp only [Nat.add_mul] at cost ⊢
    omega
  · dsimp only
    exact Nat.mul_le_mul_right _ (by omega)

end Ohlc.StoredNodes

