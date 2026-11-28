import ProvenancePass.Root
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
namespace Ohlc.ProvenancePass
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena ProvenanceB

theorem preference_finite_iff {q n : Nat} (H : Heap q) (refs : Storage.Matrices q) (dim : Dimension q n)
    (D : Scatter.Matrices n) (rep : PairRep H refs dim D) (one : Bool) (i j : Fin n)
    (g : Wire q) (gain : Int) (score : decodeWire g = .finite gain) :
    (preference H refs dim (.update one i j g)).value=true ↔
      cell D one i j=.infinity ∨ ∃ old, cell D one i j=.finite old ∧ gain<old := by
  rw [preference_selects H refs dim D rep one i j g gain score]
  cases current : cell D one i j with
  | infinity => simp [preferLeft]
  | finite old => simp [preferLeft]

theorem attached_owner_row_shared {q n : Nat} (H : Heap q) (large : 12<2^q)
    (refs owners : Storage.Matrices q) (dim : Dimension q n) (room : H.next+5<2^q)
    (ptr : Word q) (one : Bool) (i j a : Fin n) (g : Wire q) (other : a≠i)
    (P : Scatter.Matrices n) (rep : PairRep H owners dim P) :
    let out := attach H large refs owners dim room ptr (.update one i j g)
    rowPointer out.heap (if one then out.value.2.one else out.value.2.zero) dim a =
      rowPointer H (if one then owners.one else owners.zero) dim a := by
  let t : Transfer q n := .update one i j g
  let moved := emitConsume H large refs dim (show H.next+3<2^q by omega) t
  have ext : Extension H moved.heap := emit_consume_extension H large refs dim _ t
  have enough : moved.heap.next+2<2^q := by
    have next := emit_consume_next H large refs dim (show H.next+3<2^q by omega) t
    change moved.heap.next≤H.next+3 at next
    omega
  have live : (if one then owners.one else owners.zero).val<H.next := by
    cases one
    · exact rep.zero.live
    · exact rep.one.live
  have frame : rowPointer moved.heap (if one then owners.one else owners.zero) dim a =
      rowPointer H (if one then owners.one else owners.zero) dim a :=
    ext.frame _ live _
  change rowPointer (ownerUpdate moved.heap large owners dim enough ptr (preference H refs dim t).value t).heap
    (if one then (ownerUpdate moved.heap large owners dim enough ptr (preference H refs dim t).value t).value.one
     else (ownerUpdate moved.heap large owners dim enough ptr (preference H refs dim t).value t).value.zero) dim a = _
  cases replace : (preference H refs dim t).value with
  | false => exact frame
  | true =>
    have share := overwrite_shares_other_rows moved.heap (if one then owners.one else owners.zero) dim enough i j a other (pointerWire large ptr)
    have equal := share.trans frame
    cases one <;> simpa only [t,ownerUpdate,if_true,if_false,Bool.false_eq_true] using equal

theorem numeric_row_shared {q n : Nat} (H : Heap q) (large : 12<2^q)
    (refs : Storage.Matrices q) (dim : Dimension q n) (room : H.next+3<2^q)
    (one : Bool) (i j a : Fin n) (g : Wire q) (other : a≠i)
    (D : Scatter.Matrices n) (rep : PairRep H refs dim D) :
    let out := emitConsume H large refs dim room (.update one i j g)
    rowPointer out.heap (if one then out.value.one else out.value.zero) dim a =
      rowPointer H (if one then refs.one else refs.zero) dim a := by
  let t : Transfer q n := .update one i j g
  let stage := packetStage H large (transferPacketBits large dim t).value (show H.next+1<2^q by omega)
  have enough : stage.result.heap.next+2<2^q := by rw [stage.next_eq]; omega
  have live : (if one then refs.one else refs.zero).val<H.next := by
    cases one
    · exact rep.zero.live
    · exact rep.one.live
  have frame : rowPointer stage.result.heap (if one then refs.one else refs.zero) dim a =
      rowPointer H (if one then refs.one else refs.zero) dim a := stage.extended.frame _ live _
  have share := update_shares_other_rows stage.result.heap (if one then refs.one else refs.zero) dim enough i j a other g
  have joined := share.trans frame
  let loaded := consumePacket stage.result.heap large stage.result.value refs dim enough
  change rowPointer loaded.heap (if one then loaded.value.one else loaded.value.zero) dim a = _
  dsimp only [loaded,consumePacket,decodedTransferBits]
  rw [load_packet_value _ _ _ _ stage.represented]
  let update := transfer stage.result.heap refs dim enough
    ((decodeTransfer n (encodeTransfer (by omega) dim t)).getD .skip)
  change rowPointer update.heap (if one then update.value.one else update.value.zero) dim a = _
  simp only [update,decode_encode_transfer,Option.getD_some]
  cases one <;> simpa only [t,transfer,if_true,if_false,Bool.false_eq_true] using joined

theorem attached_numeric_row_shared {q n : Nat} (H : Heap q) (large : 12<2^q)
    (refs owners : Storage.Matrices q) (dim : Dimension q n) (room : H.next+5<2^q)
    (ptr : Word q) (one : Bool) (i j a : Fin n) (g : Wire q) (other : a≠i)
    (D : Scatter.Matrices n) (rep : PairRep H refs dim D) :
    let out := attach H large refs owners dim room ptr (.update one i j g)
    rowPointer out.heap (if one then out.value.1.one else out.value.1.zero) dim a =
      rowPointer H (if one then refs.one else refs.zero) dim a := by
  let t : Transfer q n := .update one i j g
  let moved := emitConsume H large refs dim (show H.next+3<2^q by omega) t
  have enough : moved.heap.next+2<2^q := by
    have next := emit_consume_next H large refs dim (show H.next+3<2^q by omega) t
    change moved.heap.next≤H.next+3 at next
    omega
  have valid : PairRep moved.heap moved.value dim (transferValue D t) := emit_consume_rep H large refs dim _ t D rep
  have live : (if one then moved.value.one else moved.value.zero).val<moved.heap.next := by
    cases one
    · exact valid.zero.live
    · exact valid.one.live
  let kept := ownerUpdate moved.heap large owners dim enough ptr (preference H refs dim t).value t
  let ref := if one then moved.value.one else moved.value.zero
  have ext : Extension moved.heap kept.heap :=
    owner_extension moved.heap large owners dim enough ptr (preference H refs dim t).value t
  have frame : rowPointer kept.heap ref dim a = rowPointer moved.heap ref dim a :=
    ext.frame ref live (payloadOffset dim a)
  have shared : rowPointer moved.heap ref dim a =
      rowPointer H (if one then refs.one else refs.zero) dim a :=
    numeric_row_shared H large refs dim (by omega) one i j a g other D rep
  have joined := frame.trans shared
  simp only [kept,ref,moved,t] at joined
  simpa only [attach] using joined

theorem pass_within_recorded_choice_budget (I : Instance) (b : Nat) (fit : InputFits I b)
    (c : Component) (pad neg : Bool) :
    let r := complete I b fit c pad neg
    r.bitOperations+2*r.size*r.size*(48*fee (globalWidth I b))≤
      51000000000000000*(N I+1)^6*(ceilLog2 (I.params.K+1))*(combinedWidth I b)^2 := by
  have pos := I.params.quota_pos
  have k : 1≤ceilLog2 (I.params.K+1) := by
    unfold ceilLog2
    rw [if_neg (by omega)]
    omega
  have size : (N I+1)^5≤(N I+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have enlarged := Nat.mul_le_mul (Nat.mul_le_mul_left 51000000000000000 size) k
  simp only [Nat.mul_one] at enlarged
  exact Nat.le_trans (complete_cost I b fit c pad neg) (Nat.mul_le_mul_right _ enlarged)

end Ohlc.ProvenancePass
