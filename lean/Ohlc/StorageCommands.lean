import Ohlc.StorageWidth

set_option autoImplicit false
namespace Ohlc
namespace Storage
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit

/-- Six q-bit fields on a read-only command tape. Matrix heap allocation is
    separate. The final field is a reserved zero field. -/
structure Packet (q : Nat) where
  opcode : Word q
  row : Word q
  col : Word q
  tag : Word q
  payload : Word q
  reserved : Word q
  deriving DecidableEq

def encodeTransfer {q n : Nat} (large : 2<2^q) (dim : Dimension q n) : Transfer q n → Packet q
  | .skip => ⟨zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q,zeroWord q⟩
  | .update one i j w => ⟨⟨if one then 2 else 1,by split <;> omega⟩,
      ⟨i.val,by have h := i.isLt; dsimp only [Dimension] at dim; omega⟩,
      ⟨j.val,by have h := j.isLt; dsimp only [Dimension] at dim; omega⟩,
      w.tag,w.payload,zeroWord q⟩

def decodeTransfer {q : Nat} (n : Nat) (p : Packet q) : Option (Transfer q n) :=
  if p.opcode.val=0 then some .skip
  else if p.opcode.val=1 ∨ p.opcode.val=2 then
    if r : p.row.val<n then
      if c : p.col.val<n then some (.update (p.opcode.val==2) ⟨p.row.val,r⟩ ⟨p.col.val,c⟩ ⟨p.tag,p.payload⟩)
      else none
    else none
  else none

theorem decode_encode_transfer {q n : Nat} (large : 2<2^q) (dim : Dimension q n) (t : Transfer q n) :
    decodeTransfer n (encodeTransfer large dim t)=some t := by
  cases t with
  | skip => rfl
  | update one i j w => cases one <;> simp [encodeTransfer,decodeTransfer,i.isLt,j.isLt]

theorem encode_transfer_injective {q n : Nat} (large : 2<2^q) (dim : Dimension q n)
    (a b : Transfer q n) (h : encodeTransfer large dim a=encodeTransfer large dim b) : a=b := by
  have eq := congrArg (decodeTransfer n) h
  rw [decode_encode_transfer,decode_encode_transfer] at eq
  exact Option.some.inj eq

theorem packet_words_bounded {q : Nat} (positive : 1≤q) (p : Packet q) :
    natWidth p.opcode.val+natWidth p.row.val+natWidth p.col.val+
      natWidth p.tag.val+natWidth p.payload.val+natWidth p.reserved.val≤6*q := by
  have a := word_width positive p.opcode
  have b := word_width positive p.row
  have c := word_width positive p.col
  have d := word_width positive p.tag
  have e := word_width positive p.payload
  have f := word_width positive p.reserved
  omega

end Storage
end Ohlc
