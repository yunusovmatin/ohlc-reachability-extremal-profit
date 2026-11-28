import WitnessCertificate.Bits
set_option autoImplicit false
namespace Ohlc.WitnessCertificate
open Storage Arena Weighted Tropical Witness

def lit {w : Nat} (room : 12<2^w) (k : Nat) (small : k≤12) : Word w := ⟨k,by omega⟩

theorem finite_wire_width {q : Nat} (s : Wire q) (z : Int) (eq : decodeWire s=.finite z) :
    z.natAbs<2^(q+1) := by
  have sz := s.payload.isLt
  have pos : 0<2^q := Nat.two_pow_pos _
  unfold decodeWire at eq
  split at eq
  · cases eq
  · split at eq
    · cases eq
      change s.payload.val<2^(q+1)
      rw [Nat.pow_succ]
      omega
    · cases eq
      change s.payload.val+1<2^(q+1)
      rw [Nat.pow_succ]
      omega

instance (w : Nat) (x : Weight) : Decidable (Fits w x) := by
  cases x
  · change Decidable True
    infer_instance
  · rename_i z
    change Decidable (z.natAbs<2^w)
    infer_instance

/-- Enforce a canonical signed representation. An unknown tag is never
    interpreted as a negative number by the certificate reader. -/
def parseGain {w : Nat} (large : 12<2^w) (p : Wire w) : Option Int :=
  match decodeWire p with
  | .infinity => none
  | .finite z =>
    if f : Fits w (.finite z) then
      if p=encodeWeight w (by omega) (.finite z) f then some z else none
    else none

theorem parse_gain_exact {w : Nat} (large : 12<2^w) (z : Int) (fit : Fits w (.finite z)) :
    parseGain large (encodeWeight w (by omega) (.finite z) fit)=some z := by
  unfold parseGain
  rw [decode_encode_weight]
  dsimp only
  rw [dif_pos fit,if_pos rfl]

theorem parse_gain_canonical {w : Nat} (large : 12<2^w) (p : Wire w) (z : Int)
    (ok : parseGain large p=some z) :
    ∃ f : Fits w (.finite z), p=encodeWeight w (by omega) (.finite z) f := by
  cases h : decodeWire p with
  | infinity => simp [parseGain,h] at ok
  | finite x =>
    by_cases f : Fits w (.finite x)
    · by_cases pEq : p=encodeWeight w (by omega) (.finite x) f
      · simp only [parseGain,h,dif_pos f,if_pos pEq,Option.some.injEq] at ok
        subst z
        exact ⟨f,pEq⟩
      · simp [parseGain,h,f,pEq] at ok
    · simp [parseGain,h,f] at ok

instance (w : Nat) (e : Code) : Decidable (CodeFits w e) := by
  unfold CodeFits
  change Decidable (_ ∧ (livePeak (codeLive e)).natAbs<2^w ∧ (codeValue e).natAbs<2^w)
  infer_instance

/-- The prior internal Code reader has defaults for invalid words. The
    certificate parser accepts only the unique re-encoding of the decoded code. -/
def parseCode {w : Nat} (large : 12<2^w) (p : CodePacket w) : Option Code :=
  let e := decodeCode p
  if fit : CodeFits w e then
    if p=encodeCode large e fit then some e else none
  else none

theorem parse_code_exact {w : Nat} (large : 12<2^w) (e : Code) (fit : CodeFits w e) :
    parseCode large (encodeCode large e fit)=some e := by
  unfold parseCode
  rw [decode_encode_code,dif_pos fit,if_pos rfl]

theorem parse_code_canonical {w : Nat} (large : 12<2^w) (p : CodePacket w) (e : Code)
    (ok : parseCode large p=some e) : ∃ f : CodeFits w e, p=encodeCode large e f := by
  by_cases f : CodeFits w (decodeCode p)
  · by_cases eq : p=encodeCode large (decodeCode p) f
    · simp only [parseCode,dif_pos f,if_pos eq,Option.some.injEq] at ok
      subst e
      exact ⟨f,eq⟩
    · simp [parseCode,f,eq] at ok
  · simp [parseCode,f] at ok

structure RefPacket (w : Nat) where
  kind : Word w
  stage : Word w
  start : Word w
  finish : Word w
  deriving DecidableEq

def RefFits {n : Nat} (w : Nat) : Ref n → Prop
  | .inl _ => True
  | .inr (k,_,_) => k<2^w

def indexWord {w n : Nat} (width : n<2^w) (i : Fin n) : Word w :=
  ⟨i.val,Nat.lt_trans i.isLt width⟩

def encodeRef {w n : Nat} (large : 12<2^w) (width : n<2^w) (r : Ref n) (fit : RefFits w r) :
    RefPacket w :=
  match r with
  | .inl k => ⟨lit large (if k.isPath then 1 else 0) (by split <;> decide),
                zeroWord w,indexWord width k.start,indexWord width k.finish⟩
  | .inr (k,i,j) => ⟨lit large 2 (by decide),⟨k,fit⟩,indexWord width i,indexWord width j⟩

def decodeRef {w : Nat} (n stages : Nat) (p : RefPacket w) : Option (Ref n) :=
  match WitnessIntegration.checkedIndex n p.start.val,WitnessIntegration.checkedIndex n p.finish.val with
  | some i,some j =>
    if p.kind.val=2 then
      if p.stage.val<stages then some (.inr (p.stage.val,i,j)) else none
    else if p.stage.val=0 then
      if p.kind.val=0 then some (.inl ⟨false,i,j⟩)
      else if p.kind.val=1 then some (.inl ⟨true,i,j⟩) else none
    else none
  | _,_ => none

def InStages {n : Nat} (d : Nat) : Ref n → Prop
  | .inl _ => True
  | .inr (k,_,_) => k<d

theorem decode_encode_ref {w n : Nat} (large : 12<2^w) (width : n<2^w) (r : Ref n)
    (fit : RefFits w r) (d : Nat) (bounded : InStages d r) :
    decodeRef n d (encodeRef large width r fit)=some r := by
  cases r with
  | inl k =>
    rcases k with ⟨p,i,j⟩
    cases p <;> simp [encodeRef,decodeRef,lit,zeroWord,indexWord,WitnessIntegration.checked_index_value _ i rfl,
      WitnessIntegration.checked_index_value _ j rfl]
  | inr k =>
    rcases k with ⟨s,i,j⟩
    change s<d at bounded
    simp [encodeRef,decodeRef,lit,indexWord,WitnessIntegration.checked_index_value _ i rfl,
      WitnessIntegration.checked_index_value _ j rfl,bounded]

end Ohlc.WitnessCertificate
