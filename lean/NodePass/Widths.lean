import NodePass.Leaf
set_option autoImplicit false
namespace Ohlc.NodePass
open Storage Bit Arena Witness WitnessCertificate Tropical

theorem join_operand_width {n w : Nat} (a b : Node n (Ref n))
    (ha : NodeFits w a) (hb : NodeFits w b) :
    a.count+b.count<2^(w+1) ∧ (a.gain+b.gain).natAbs<2^(w+1) := by
  have h₁ : a.gain.natAbs<2^w := ha.2.1
  have h₂ : b.gain.natAbs<2^w := hb.2.1
  have tri := Int.natAbs_add_le a.gain b.gain
  rw [Nat.pow_succ]
  exact ⟨by have := ha.1; have := hb.1; omega,by omega⟩

theorem decoded_leaf_fields {w n d : Nat} (large : 12<2^w) (packet : SlotPacket w)
    (v : Node n (Ref n)) (e : Weighted.Code)
    (decoded : decodeSlot large n d packet=some (some v)) (leaf : v.instruction=.edge e) :
    CodeFits w e := by
  have fit := (decoded_node_width large packet v decoded).1.2.2
  rw [leaf] at fit
  exact fit

end Ohlc.NodePass

