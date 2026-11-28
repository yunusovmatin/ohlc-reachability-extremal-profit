import Ohlc.ArenaCodeNodes

set_option autoImplicit false
set_option maxRecDepth 4096
namespace Ohlc
namespace Arena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage

inductive CodesRep {q : Nat} (H : Heap q) (large : 12<2^q) : Word q → List Code → Prop
  | nil : CodesRep H large (zeroWord q) []
  | cons (p tail : Word q) (packet : CodePacket q) (e : Code) (es : List Code)
      (node : NodeRep H p large packet tail) (decode : decodeCode packet=e)
      (rest : CodesRep H large tail es) : CodesRep H large p (e::es)

theorem codes_rep_extension {q : Nat} {H J : Heap q} (ext : Extension H J)
    (large : 12<2^q) (p : Word q) (es : List Code) (rep : CodesRep H large p es) :
    CodesRep J large p es := by
  induction rep with
  | nil => exact .nil
  | cons p tail packet e es node decode rest ih =>
    exact .cons p tail packet e es (node_rep_extension ext p large packet tail node) decode ih

/-- Serialise every supplied generated record and the list tail pointer.
    The returned equality is a proved allocation invariant, not a premise. -/
def storeCodes {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    {a : Action q (Word q) // a.heap.next=H.next+es.length} :=
  match es with
  | [] => ⟨⟨zeroWord q,H,4*fee q⟩,by simp only [List.length_nil,Nat.add_zero]⟩
  | e::es =>
    let rest := storeCodes H large es (fun x hx=>fits x (List.mem_cons_of_mem e hx)) (by simp only [List.length_cons] at room; omega)
    let head := storeCodeNode rest.val.heap large e (fits e List.mem_cons_self) rest.val.value (by
      have next:=rest.property
      simp only [List.length_cons] at room
      omega)
    ⟨⟨head.value,head.heap,rest.val.bitOperations+head.bitOperations+8*fee q⟩,by
      dsimp only [head]
      rw [store_node_next,rest.property]
      simp only [List.length_cons]; omega⟩

theorem store_codes_extension {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    Extension H (storeCodes H large es fits room).val.heap := by
  induction es with
  | nil => exact extension_refl H
  | cons e es ih =>
    dsimp only [storeCodes]
    exact extension_trans (ih _ _) (store_node_extension _ large e _ _ _)

theorem store_codes_rep {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    CodesRep (storeCodes H large es fits room).val.heap large (storeCodes H large es fits room).val.value es := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    dsimp only [storeCodes]
    apply CodesRep.cons
    · exact store_node_rep _ large e _ _ _
    · exact decode_encode_code large e _
    · exact codes_rep_extension (store_node_extension _ large e _ _ _) large _ es (ih _ _)

theorem store_codes_words {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    (storeCodes H large es fits room).val.heap.allocatedWords=H.allocatedWords+11*es.length := by
  induction es with
  | nil => dsimp only [storeCodes,List.length_nil]; omega
  | cons e es ih =>
    dsimp only [storeCodes]
    rw [store_node_words,ih]
    simp only [List.length_cons,Nat.mul_add]; omega

theorem store_codes_cost {q : Nat} (H : Heap q) (large : 12<2^q) (es : List Code)
    (fits : ∀e∈es,CodeFits q e) (room : H.next+es.length<2^q) :
    (storeCodes H large es fits room).val.bitOperations≤(108*es.length+4)*fee q := by
  induction es with
  | nil => dsimp only [storeCodes,List.length_nil]; omega
  | cons e es ih =>
    have tail := ih (fun x hx=>fits x (List.mem_cons_of_mem e hx))
      (show H.next+es.length<2^q by simp only [List.length_cons] at room; omega)
    let ff := fun x hx=>fits x (List.mem_cons_of_mem e hx)
    let rr : H.next+es.length<2^q := by simp only [List.length_cons] at room; omega
    let rest := storeCodes H large es ff rr
    have head := store_node_cost rest.val.heap large e (fits e List.mem_cons_self) rest.val.value
      (show rest.val.heap.next+1<2^q by rw [rest.property]; simp only [List.length_cons] at room; omega)
    dsimp only [rest] at head
    dsimp only [storeCodes]
    simp only [List.length_cons,Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at tail head ⊢
    omega

end Arena
end Ohlc
