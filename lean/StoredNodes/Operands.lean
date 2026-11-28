import StoredNodes.Main
set_option autoImplicit false
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredKeys

/-- All wire decoder operands fit even when their canonical test fails. -/
theorem packet_decode_operands {w : Nat} (large : 12<2^w) (p : SlotPacket w) :
    CodeFits (w+1) (decodeCode p.code) ∧
    (∀ z,decodeWire p.gain=.finite z → z.natAbs<2^(w+1)) ∧
    p.start.val<2^w ∧ p.finish.val<2^w ∧ p.count.val<2^w :=
  ⟨read_code_packet_width large p.code,fun z h => finite_wire_width p.gain z h,
    p.start.isLt,p.finish.isLt,p.count.isLt⟩

theorem physical_access_width {w : Nat} (x : External w) (trusted : BoundaryOK x)
    (base p i : Nat) (physical : base+15+22*p≤x.words.size) (iLt : i<22*p) :
    base+15+i<x.words.size ∧ base+15+i<2^w ∧ p+1<2^w := by
  have bound := trusted.2.2
  rw [trusted.2.1] at bound
  omega

theorem stored_field_allocated {w p : Nat} (H : Heap w) (ptr : Word w) (space : 22*p+2<2^w)
    (fields : List (Word w)) (rep : WirePool H ptr p space fields) (i : Fin p) (j : Fin 22) :
    ptr.val<H.next ∧ 2≤(fieldOffset space i j).val ∧
      (fieldOffset space i j).val<2+(H.memory ptr ⟨1,by omega⟩).val := by
  have iLt := i.isLt
  have jLt := j.isLt
  rw [rep.length]
  change _ ∧ 2≤22*i.val+j.val+2 ∧ 22*i.val+j.val+2<2+22*p
  exact ⟨rep.live,by omega,by omega⟩

theorem query_lookup_operand {w : Nat} (I : Instance) (large : 12<2^w) (id : Fin 10)
    (a : QueryImage w) (shape : QueryShape I large id a) (r : Ref (Bridge.vertices I).length)
    (stages : InStages a.hdr.stages.val r) :
    cellIndex a.hdr.stages.val r<2^parserWidth w :=
  cell_index_width a.hdr.stages (shape.2.1 ▸ a.hdr.dimension.isLt) r stages

theorem priority_operand (I : Instance) (b : Nat) (s : Word (globalWidth I b+1)) :
    2*N I+3+s.val<2^parserWidth (globalWidth I b+1) := by
  let w := globalWidth I b+1
  have q : N I+1<2^(globalWidth I b) := by
    have cap := global_cubic_capacity I b
    have a : 1≤N I+1 := by omega
    have bound := raise_pow a (show 1≤3 by decide)
    rw [Nat.pow_one] at bound
    omega
  have sw : s.val<2^w := s.isLt
  have wp : 1≤w := by dsimp only [w]; omega
  have small : 2*N I+3+s.val≤2^w*4 := by
    have e : 2^(globalWidth I b+1)=2^(globalWidth I b)*2 := Nat.pow_succ ..
    change 2^w=_ at e
    omega
  have cap : 2^w*4<2^parserWidth w := by
    rw [←show 2^(w+2)=2^w*4 by rw [Nat.pow_add]]
    exact Nat.pow_lt_pow_right (by decide) (by unfold parserWidth;omega)
  exact Nat.lt_of_le_of_lt small cap

end Ohlc.StoredNodes

