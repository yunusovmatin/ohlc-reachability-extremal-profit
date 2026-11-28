import ParserRepair
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.RecordStore
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier StoredNodes Tropical CompleteVerifier ParserRepair

def finitePair (cap tag payload : Nat) : Bool :=
  decide (tag=1 ∨ (tag=2 ∧ payload+1<cap))

def weightPair (cap tag payload : Nat) : Bool :=
  decide (tag=0 ∧ payload=0) || finitePair cap tag payload

def refFieldsOK (n d tag stage start finish : Nat) : Bool :=
  decide (start<n ∧ finish<n ∧ ((tag=2 ∧ stage<d) ∨ ((tag=0 ∨ tag=1) ∧ stage=0)))

theorem finite_pair_exact {w : Nat} (large : 12<2^w) (cap : Nat) (same : cap=2^w)
    (p : Wire w) : finitePair cap p.tag.val p.payload.val=(gainBound large cap same p).isSome := by
  rcases p with ⟨tag,payload⟩
  subst cap
  have pay := payload.isLt
  unfold finitePair gainBound decodeWire
  dsimp only
  by_cases z : tag.val=0
  · simp [z]
  · by_cases o : tag.val=1
    · simp [z,o,pay,encodeWeight,Fin.ext_iff]
    · by_cases small : payload.val+1<2^w
      · by_cases t : tag.val=2 <;> simp [z,o,small,t,encodeWeight,Fin.ext_iff,Int.natAbs]
      · simp [z,o,small,Int.natAbs]

theorem weight_pair_exact {w : Nat} (large : 12<2^w) (cap : Nat) (same : cap=2^w)
    (p : Wire w) : weightPair cap p.tag.val p.payload.val=(weightBound large cap same p).isSome := by
  have blank : (p.tag.val=0 ∧ p.payload.val=0) ↔ p=infinityWire w := by
    constructor
    · intro h
      cases p with
      | mk tag payload => exact Wire.mk.injEq .. |>.mpr ⟨Fin.ext h.1,Fin.ext h.2⟩
    · intro h; subst p; exact ⟨rfl,rfl⟩
  unfold weightPair weightBound
  rw [finite_pair_exact large cap same p]
  by_cases z : p=infinityWire w
  · have h := blank.mpr z
    simp only [h.1,h.2,and_self,decide_true,Bool.true_or,if_pos z,Option.isSome_some]
  · have h : ¬(p.tag.val=0 ∧ p.payload.val=0) := fun h=>z (blank.mp h)
    simp only [h,decide_false,Bool.false_or,if_neg z,Option.isSome_map]

theorem ref_fields_exact {w : Nat} (n d : Nat) (p : RefPacket w) :
    refFieldsOK n d p.kind.val p.stage.val p.start.val p.finish.val=(decodeRef n d p).isSome := by
  unfold refFieldsOK decodeRef WitnessIntegration.checkedIndex
  by_cases i : p.start.val<n <;> by_cases j : p.finish.val<n
  · simp only [i,j,dif_pos,true_and]
    by_cases t : p.kind.val=2
    · by_cases s : p.stage.val<d <;> simp [t,s]
    · by_cases z : p.stage.val=0
      · by_cases a : p.kind.val=0 <;> by_cases b : p.kind.val=1 <;> simp [t,z,a,b]
      · simp [t,z]
  · simp [i,j]
  · simp [i,j]
  · simp [i,j]

end Ohlc.RecordStore



