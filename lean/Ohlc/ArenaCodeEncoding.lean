import Ohlc.StorageKernel

set_option autoImplicit false
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

def terminalNumber : Terminal → Nat | .live => 0 | .nonloss => 1 | .loss => 2
def numberTerminal (i : Nat) : Terminal := if i=0 then .live else if i=1 then .nonloss else .loss

def codeIndex : Code → Nat
  | .noStop i _ | .firstLoss i _ _ | .firstDisable i _ _ | .repeatLoss i _ _ |
    .repeatDisable i _ _ | .finishWaiting i | .finishActive i _ _ => i
  | .marking _ => 0
  | .padding t => terminalNumber t

def codeLive : Code → Live
  | .noStop _ l | .firstLoss _ l _ | .firstDisable _ l _ | .marking l => l
  | _ => .waiting

def livePeak : Live → Int | .waiting => 0 | .active h => h

def codeValue : Code → Int
  | .firstLoss _ _ f | .firstDisable _ _ f | .repeatLoss _ _ f |
    .repeatDisable _ _ f | .finishActive _ _ f => f
  | _ => 0

def codeFlag : Code → Bool
  | .repeatLoss _ z _ | .repeatDisable _ z _ | .finishActive _ z _ => z
  | _ => false

def codeTag : Code → Nat
  | .noStop _ _ => 0 | .firstLoss _ _ _ => 1 | .firstDisable _ _ _ => 2
  | .repeatLoss _ _ _ => 3 | .repeatDisable _ _ _ => 4 | .finishWaiting _ => 5
  | .finishActive _ _ _ => 6 | .marking _ => 7 | .padding _ => 8

def CodeFits (q : Nat) (e : Code) : Prop := codeIndex e<2^q ∧
  Fits q (.finite (livePeak (codeLive e))) ∧ Fits q (.finite (codeValue e))

structure CodePacket (q : Nat) where
  tag : Word q
  index : Word q
  active : Word q
  peak : Wire q
  finalPeak : Wire q
  flag : Word q
  deriving DecidableEq

def finiteDecode {q : Nat} (w : Wire q) : Int :=
  match decodeWire w with | .infinity => 0 | .finite z => z

def encodedLive {q : Nat} (p : CodePacket q) : Live :=
  if p.active.val=0 then .waiting else .active (finiteDecode p.peak)

def encodeCode {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) : CodePacket q :=
  ⟨⟨codeTag e,by cases e <;> dsimp only [codeTag] <;> omega⟩,⟨codeIndex e,fit.1⟩,
    ⟨match codeLive e with | .waiting => 0 | .active _ => 1,by split <;> omega⟩,
    encodeWeight q (by omega) (.finite (livePeak (codeLive e))) fit.2.1,
    encodeWeight q (by omega) (.finite (codeValue e)) fit.2.2,
    ⟨if codeFlag e then 1 else 0,by split <;> omega⟩⟩

def decodeCode {q : Nat} (p : CodePacket q) : Code :=
  match p.tag.val with
  | 0 => .noStop p.index.val (encodedLive p)
  | 1 => .firstLoss p.index.val (encodedLive p) (finiteDecode p.finalPeak)
  | 2 => .firstDisable p.index.val (encodedLive p) (finiteDecode p.finalPeak)
  | 3 => .repeatLoss p.index.val (p.flag.val==1) (finiteDecode p.finalPeak)
  | 4 => .repeatDisable p.index.val (p.flag.val==1) (finiteDecode p.finalPeak)
  | 5 => .finishWaiting p.index.val
  | 6 => .finishActive p.index.val (p.flag.val==1) (finiteDecode p.finalPeak)
  | 7 => .marking (encodedLive p)
  | 8 => .padding (numberTerminal p.index.val)
  | _ => .finishWaiting 0

theorem finite_decode_encode {q : Nat} (large : 2<2^q) (z : Int) (fit : Fits q (.finite z)) :
    finiteDecode (encodeWeight q large (.finite z) fit)=z := by
  unfold finiteDecode; rw [decode_encode_weight]

theorem encoded_live_value {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) :
    encodedLive (encodeCode large e fit)=codeLive e := by
  change (if (match codeLive e with | .waiting => 0 | .active _ => 1)=0 then .waiting
    else .active (finiteDecode (encodeWeight q (by omega) (.finite (livePeak (codeLive e))) fit.2.1)))=codeLive e
  rw [finite_decode_encode]
  cases codeLive e <;> rfl

theorem decode_encode_code {q : Nat} (large : 12<2^q) (e : Code) (fit : CodeFits q e) :
    decodeCode (encodeCode large e fit)=e := by
  have live := encoded_live_value large e fit
  cases e with
  | noStop i l => simpa only [decodeCode,encodeCode,codeTag,codeIndex] using congrArg (Code.noStop i) live
  | firstLoss i l f =>
    simpa only [decodeCode,encodeCode,codeTag,codeIndex,codeValue,finite_decode_encode,codeLive] using
      congrArg (fun x => Code.firstLoss i x f) live
  | firstDisable i l f =>
    simpa only [decodeCode,encodeCode,codeTag,codeIndex,codeValue,finite_decode_encode,codeLive] using
      congrArg (fun x => Code.firstDisable i x f) live
  | repeatLoss i z f | repeatDisable i z f | finishActive i z f =>
    cases z <;> simp [decodeCode,encodeCode,codeTag,codeIndex,codeValue,codeFlag,finite_decode_encode]
  | finishWaiting i => rfl
  | marking l => simpa only [decodeCode,encodeCode,codeTag] using congrArg Code.marking live
  | padding t => cases t <;> rfl

def codeField {q : Nat} (p : CodePacket q) (i : Fin 8) : Word q :=
  match i.val with
  | 0 => p.tag | 1 => p.index | 2 => p.active | 3 => p.peak.tag
  | 4 => p.peak.payload | 5 => p.finalPeak.tag | 6 => p.finalPeak.payload | _ => p.flag

def packetOfFields {q : Nat} (f : Fin 8 → Word q) : CodePacket q :=
  ⟨f 0,f 1,f 2,⟨f 3,f 4⟩,⟨f 5,f 6⟩,f 7⟩

theorem packet_of_code_fields {q : Nat} (p : CodePacket q) : packetOfFields (codeField p)=p := by
  cases p; rfl

end Arena
end Ohlc
