import WitnessCertificate.Fields
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Bit Arena Weighted Tropical Witness

structure SlotPacket (w : Nat) where
  tag : Word w
  start : Word w
  finish : Word w
  count : Word w
  gain : Wire w
  left : RefPacket w
  right : RefPacket w
  code : CodePacket w
  deriving DecidableEq

def blankRef (w : Nat) : RefPacket w :=
  ⟨zeroWord w,zeroWord w,zeroWord w,zeroWord w⟩

def blankCode (w : Nat) : CodePacket w :=
  ⟨zeroWord w,zeroWord w,zeroWord w,infinityWire w,infinityWire w,zeroWord w⟩

def blankSlot (w : Nat) : SlotPacket w :=
  ⟨zeroWord w,zeroWord w,zeroWord w,zeroWord w,infinityWire w,blankRef w,blankRef w,blankCode w⟩

def InstructionFits {n : Nat} (w : Nat) : Instruction (Ref n) → Prop
  | .empty => True
  | .edge e => CodeFits w e
  | .join l r => RefFits w l ∧ RefFits w r

def InstructionStages {n : Nat} (d : Nat) : Instruction (Ref n) → Prop
  | .join l r => InStages d l ∧ InStages d r
  | _ => True

def NodeFits {n : Nat} (w : Nat) (x : Witness.Node n (Ref n)) : Prop :=
  x.count<2^w ∧ Fits w (.finite x.gain) ∧ InstructionFits w x.instruction

def encodeNode {w n : Nat} (large : 12<2^w) (width : n<2^w)
    (x : Witness.Node n (Ref n)) (f : NodeFits w x) : SlotPacket w :=
  let base : SlotPacket w :=
    ⟨zeroWord w,indexWord width x.start,indexWord width x.finish,⟨x.count,f.1⟩,
      encodeWeight w (by omega) (.finite x.gain) f.2.1,blankRef w,blankRef w,blankCode w⟩
  match e : x.instruction with
  | .empty => {base with tag:=lit large 1 (by decide)}
  | .edge c =>
    {base with tag:=lit large 2 (by decide),code:=encodeCode large c (by have h:=f.2.2; rw [e] at h; exact h)}
  | .join l r =>
    have fit : RefFits w l ∧ RefFits w r := by have h:=f.2.2; rw [e] at h; exact h
    {base with tag:=lit large 3 (by decide),left:=encodeRef large width l fit.1,right:=encodeRef large width r fit.2}

def decodeInstruction {w n : Nat} (large : 12<2^w) (stages : Nat) (p : SlotPacket w) :
    Option (Instruction (Ref n)) :=
  if p.tag.val=1 then
    if p.left=blankRef w ∧ p.right=blankRef w ∧ p.code=blankCode w then some .empty else none
  else if p.tag.val=2 then
    if p.left=blankRef w ∧ p.right=blankRef w then (parseCode large p.code).map Instruction.edge else none
  else if p.tag.val=3 then
    if p.code=blankCode w then do
      let a ← decodeRef n stages p.left
      let b ← decodeRef n stages p.right
      return .join a b
    else none
  else none

/-- Outer `none` means malformed. `some none` is the only absent-node
    marker, with a zero-filled record. -/
def decodeSlot {w : Nat} (large : 12<2^w) (n stages : Nat) (p : SlotPacket w) :
    Option (Option (Witness.Node n (Ref n))) :=
  if p.tag.val=0 then
    if p=blankSlot w then some none else none
  else do
    let i ← WitnessIntegration.checkedIndex n p.start.val
    let j ← WitnessIntegration.checkedIndex n p.finish.val
    let g ← parseGain large p.gain
    let e ← decodeInstruction (n:=n) large stages p
    return some ⟨i,j,p.count.val,g,e⟩

theorem decode_blank {w : Nat} (large : 12<2^w) (n d : Nat) :
    decodeSlot large n d (blankSlot w)=some none := by simp [decodeSlot,blankSlot,zeroWord]

theorem decode_encode_node {w n : Nat} (large : 12<2^w) (width : n<2^w)
    (x : Witness.Node n (Ref n)) (f : NodeFits w x) (stages : Nat) (h : InstructionStages stages x.instruction) :
    decodeSlot large n stages (encodeNode large width x f)=some (some x) := by
  rcases x with ⟨i,j,c,g,e⟩
  have vi := WitnessIntegration.checked_index_value (indexWord width i).val i rfl
  have vj := WitnessIntegration.checked_index_value (indexWord width j).val j rfl
  cases e with
  | empty =>
    simp [decodeSlot,encodeNode,decodeInstruction,lit,blankSlot,vi,vj,parse_gain_exact]
  | edge e =>
    simp [decodeSlot,encodeNode,decodeInstruction,lit,blankSlot,vi,vj,parse_gain_exact,parse_code_exact]
  | join a b =>
    have bound : InStages stages a ∧ InStages stages b := h
    simp [decodeSlot,encodeNode,decodeInstruction,lit,blankSlot,vi,vj,parse_gain_exact,
      decode_encode_ref _ _ _ _ _ bound.1,decode_encode_ref _ _ _ _ _ bound.2]

def slotFields {w : Nat} (p : SlotPacket w) : List (Word w) :=
  [p.tag,p.start,p.finish,p.count,p.gain.tag,p.gain.payload,
   p.left.kind,p.left.stage,p.left.start,p.left.finish,p.right.kind,p.right.stage,p.right.start,p.right.finish,
   p.code.tag,p.code.index,p.code.active,p.code.peak.tag,p.code.peak.payload,p.code.finalPeak.tag,p.code.finalPeak.payload,p.code.flag]

def slotOfFields {w : Nat} : List (Word w) → Option (SlotPacket w)
  | [tag,i,j,c,g,gv,l,ls,li,lj,r,rs,ri,rj,k,ki,a,p,pv,f,fv,b] =>
      some ⟨tag,i,j,c,⟨g,gv⟩,⟨l,ls,li,lj⟩,⟨r,rs,ri,rj⟩,⟨k,ki,a,⟨p,pv⟩,⟨f,fv⟩,b⟩⟩
  | _ => none

theorem slot_fields_length {w : Nat} (p : SlotPacket w) : (slotFields p).length=22 := rfl

theorem slot_fields_roundtrip {w : Nat} (p : SlotPacket w) : slotOfFields (slotFields p)=some p := by
  rcases p with ⟨t,i,j,c,⟨g,gv⟩,⟨l,ls,li,lj⟩,⟨r,rs,ri,rj⟩,⟨k,ki,a,⟨p,pv⟩,⟨f,fv⟩,b⟩⟩
  rfl

def encodeSlotBits {w : Nat} (p : SlotPacket w) : List Bool :=
  wordStream (slotFields p)

def parseSlotBits {w : Nat} (large : 12<2^w) (n d : Nat) (bits : List Bool) :
    Option (Option (Witness.Node n (Ref n))) :=
  ((parseWords w 22 bits).bind slotOfFields).bind (decodeSlot large n d)

theorem slot_bit_length {w : Nat} (p : SlotPacket w) : (encodeSlotBits p).length=22*w := by
  rw [encodeSlotBits,word_stream_length,slot_fields_length]

theorem slot_bit_value {w : Nat} (large : 12<2^w) (n d : Nat) (p : SlotPacket w) :
    parseSlotBits large n d (encodeSlotBits p)=decodeSlot large n d p := by
  have eq := parse_words_roundtrip (slotFields p)
  rw [slot_fields_length] at eq
  simp only [parseSlotBits,encodeSlotBits,eq,Option.bind_some,slot_fields_roundtrip]

theorem reject_slot_length {w : Nat} (large : 12<2^w) (n d : Nat) (bs : List Bool)
    (bad : bs.length≠22*w) : parseSlotBits large n d bs=none := by
  simp [parseSlotBits,reject_wrong_length _ _ _ bad]

end Ohlc.WitnessCertificate
