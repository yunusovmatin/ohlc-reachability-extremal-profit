import StoredNodes.Packet
set_option autoImplicit false
set_option maxRecDepth 8192
namespace Ohlc.StoredNodes
open Storage Bit Arena Weighted Witness WitnessCertificate GuardedVerifier Tropical

/-- Build the comparison bound using one doubling per encoded bit.
    Every intermediate is at most the final bound. -/
def doubleWork (width : Nat) : Nat → Nat → Nat → BitWork Nat
  | 0,x,cost => ⟨x,cost+8*fee width⟩
  | n+1,x,cost => doubleWork width n (x+x) (cost+8*fee width)

theorem double_value (width n x cost : Nat) :
    (doubleWork width n x cost).value=x*2^n := by
  induction n generalizing x cost with
  | zero => simp [doubleWork]
  | succ n ih => simp only [doubleWork,ih,Nat.pow_succ,Nat.add_mul,Nat.mul_two,Nat.mul_add]

theorem double_cost (width n x cost : Nat) :
    (doubleWork width n x cost).bitOperations=cost+(8*n+8)*fee width := by
  induction n generalizing x cost with
  | zero => simp [doubleWork]
  | succ n ih =>
    simp only [doubleWork,ih,Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega

theorem double_operand (w n : Nat) (le : n≤w) : 2^n<2^(w+2) :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) le) (Nat.pow_lt_pow_right (by decide) (by omega))

def gainBound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : Wire w) : Option Int :=
  match decodeWire p with
  | .infinity => none
  | .finite z =>
    if h : z.natAbs<cap then
      let f : Fits w (.finite z) := by change z.natAbs<2^w; rwa [←eq]
      if p=encodeWeight w (by omega) (.finite z) f then some z else none
    else none

theorem gain_bound_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : Wire w) :
    gainBound large cap eq p=parseGain large p := by
  subst cap
  cases h : decodeWire p <;> simp only [gainBound,parseGain,h,Fits]

def codeBound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : CodePacket w) : Option Code :=
  let e := decodeCode p
  if h : codeIndex e<cap ∧ (livePeak (codeLive e)).natAbs<cap ∧ (codeValue e).natAbs<cap then
    let f : CodeFits w e := by unfold CodeFits; change codeIndex e<2^w ∧ _ ∧ _; simpa only [←eq,Fits] using h
    if p=encodeCode large e f then some e else none
  else none

theorem code_bound_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w) (p : CodePacket w) :
    codeBound large cap eq p=parseCode large p := by
  subst cap
  unfold codeBound parseCode
  by_cases h : CodeFits w (decodeCode p)
  · have same : codeIndex (decodeCode p)<2^w ∧ (livePeak (codeLive (decodeCode p))).natAbs<2^w ∧
        (codeValue (decodeCode p)).natAbs<2^w := h
    simp only [dif_pos h,dif_pos same]
  · have same : ¬ (codeIndex (decodeCode p)<2^w ∧ (livePeak (codeLive (decodeCode p))).natAbs<2^w ∧
        (codeValue (decodeCode p)).natAbs<2^w) := h
    simp only [dif_neg h,dif_neg same]

def instrBound {w n : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (stages : Nat) (p : SlotPacket w) : Option (Instruction (Ref n)) :=
  if p.tag.val=1 then
    if p.left=blankRef w ∧ p.right=blankRef w ∧ p.code=blankCode w then some .empty else none
  else if p.tag.val=2 then
    if p.left=blankRef w ∧ p.right=blankRef w then (codeBound large cap eq p.code).map Instruction.edge else none
  else if p.tag.val=3 then
    if p.code=blankCode w then do
      let a ← decodeRef n stages p.left
      let b ← decodeRef n stages p.right
      return .join a b
    else none
  else none

theorem instr_bound_exact {w n : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (stages : Nat) (p : SlotPacket w) :
    instrBound (n:=n) large cap eq stages p=decodeInstruction large stages p := by
  simp only [instrBound,decodeInstruction,code_bound_exact]

def decodeBound {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d : Nat) (p : SlotPacket w) : Option (Cell n) :=
  if p.tag.val=0 then
    if p=blankSlot w then some none else none
  else do
    let i ← WitnessIntegration.checkedIndex n p.start.val
    let j ← WitnessIntegration.checkedIndex n p.finish.val
    let g ← gainBound large cap eq p.gain
    let e ← instrBound (n:=n) large cap eq d p
    return some ⟨i,j,p.count.val,g,e⟩

theorem decode_bound_exact {w : Nat} (large : 12<2^w) (cap : Nat) (eq : cap=2^w)
    (n d : Nat) (p : SlotPacket w) :
    decodeBound large cap eq n d p=decodeSlot large n d p := by
  simp only [decodeBound,decodeSlot,gain_bound_exact,instr_bound_exact]

end Ohlc.StoredNodes

