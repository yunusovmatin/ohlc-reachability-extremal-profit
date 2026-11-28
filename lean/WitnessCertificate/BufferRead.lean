import WitnessCertificate.Serial
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit

def readBuffer {w : Nat} (H : Heap w) (b : Buffer w) : BitWork (Option (List (Word w))) :=
  if extent : b.length.val+2<2^w then
    if b.segment.val<H.next then
      let en := enumWork w b.length.val
      let body := mapWork w
        (fun (i : Fin b.length.val) => readWord H b.segment
          ⟨i.val+2,by have h:=i.isLt; omega⟩) en.value
      ⟨some body.value,en.bitOperations+body.bitOperations+12*fee w⟩
    else ⟨none,12*fee w⟩
  else ⟨none,12*fee w⟩

theorem read_buffer_exact {w : Nat} (H : Heap w) (b : Buffer w) (ws : List (Word w))
    (r : BufferRep H b ws) : (readBuffer H b).value=some ws := by
  have extent : b.length.val+2<2^w := by rw [r.length]; exact r.extent
  simp only [readBuffer,dif_pos extent,if_pos r.live,map_work_value,enum_work_value,readWord,Option.some.injEq]
  apply List.ext_getElem
  · simp [r.length]
  · intro i il ir
    simp only [List.getElem_map,List.getElem_finRange]
    exact r.cells ⟨i,ir⟩

theorem read_buffer_cost {w : Nat} (H : Heap w) (b : Buffer w) :
    (readBuffer H b).bitOperations≤(25*b.length.val+20)*fee w := by
  unfold readBuffer
  split
  · rename_i extent
    split
    · have cost := map_work_cost w (fun (i : Fin b.length.val) => readWord H b.segment
          ⟨i.val+2,by have h:=i.isLt; omega⟩) (enumWork w b.length.val).value 1
          (by intro i _; simp [readWord])
      change _+(mapWork w _ (enumWork w b.length.val).value).bitOperations+_≤_
      rw [enum_work_value] at ⊢
      rw [enum_work_value,List.length_finRange] at cost
      change (12*b.length.val+4)*fee w+_+_≤_
      change _+_+_≤_
      simp only [Nat.add_mul,Nat.mul_assoc] at cost ⊢
      omega
    · exact Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (by omega)

theorem emitted_buffer_decodes (I : Instance) (b : Nat) (fit : InputFits I b) :
    let out := emit I b fit
    ((readBuffer out.buffer.heap out.buffer.value).value.bind
      (fun ws => parse (widened_large (Arena.global_large I b)) (wordStream ws))) =
        some (actualImage I b fit) := by
  dsimp only
  have rep := (emit_buffer I b fit).1
  rw [read_buffer_exact _ _ _ rep]
  exact actual_roundtrip I b fit

end Ohlc.WitnessCertificate

