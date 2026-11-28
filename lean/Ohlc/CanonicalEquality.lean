import Ohlc.VertexFilteredRoot

set_option autoImplicit false
namespace Ohlc
namespace CanonicalArena
open Weighted Tropical Preparation Arithmetic Total Bit PrepareBit EagerBit GraphBit Storage Arena Frontend CacheArena VertexArena

def decodeFields (tag index : Nat) (peak : Int) : Vertex :=
  match tag with
  | 0=>.boundary index .waiting | 1=>.boundary index (.active peak)
  | 2=>.postLoss index false | 3=>.postLoss index true
  | 4=>.terminal .live | 5=>.terminal .nonloss | _=>.terminal .loss

theorem decode_vertex_fields (v : Vertex) : decodeFields (vertexTag v) (vertexIndex v) (vertexPeak v)=v := by
  cases v with
  | boundary i l => cases l <;> rfl
  | postLoss i z => cases z <;> rfl
  | terminal t => cases t <;> rfl

theorem fields_equal_iff (x y : Vertex) :
    vertexTag x=vertexTag y ∧ vertexIndex x=vertexIndex y ∧ vertexPeak x=vertexPeak y ↔ x=y := by
  constructor
  · intro h
    calc
      x=decodeFields (vertexTag x) (vertexIndex x) (vertexPeak x) := (decode_vertex_fields x).symm
      _=decodeFields (vertexTag y) (vertexIndex y) (vertexPeak y) := by rw [h.1,h.2.1,h.2.2]
      _=y := decode_vertex_fields y
  · intro eq; subst y; exact ⟨rfl,rfl,rfl⟩

def equalVertex (q : Nat) (x y : Vertex) : BitWork Bool :=
  let tag:=decide (vertexTag x=vertexTag y)
  let index:=decide (vertexIndex x=vertexIndex y)
  let peak:=decide (vertexPeak x=vertexPeak y)
  ⟨tag && index && peak,
    school (natWidth (vertexTag x)) (natWidth (vertexTag y))+
    school (natWidth (vertexIndex x)) (natWidth (vertexIndex y))+
    school (intWidth (vertexPeak x)) (intWidth (vertexPeak y))+12*fee q⟩

theorem equal_vertex_value (q : Nat) (x y : Vertex) : (equalVertex q x y).value=true ↔ x=y := by
  simp only [equalVertex,Bool.and_eq_true,decide_eq_true_eq]
  simpa only [and_assoc] using fields_equal_iff x y

theorem nat_school_fee {q : Nat} (large : 12<2^q) (x y : Nat) (hx : x<2^q) (hy : y<2^q) :
    school (natWidth x) (natWidth y)≤fee q := by
  have pos : 1≤q := by cases q with | zero=>simp at large | succ n=>omega
  have a:=nat_width_of_magnitude x q pos hx
  have b:=nat_width_of_magnitude y q pos hy
  have sum : natWidth x+natWidth y+1≤3*(q+3) := by omega
  have sq:=Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left sum 2)
  dsimp only [school,fee]
  simp only [Nat.mul_pow,Nat.reducePow,Nat.mul_assoc] at sq ⊢; omega

theorem vertex_tag_small (v : Vertex) : vertexTag v<7 := by
  cases v with
  | boundary i l => cases l <;> dsimp only [vertexTag] <;> omega
  | postLoss i z => cases z <;> dsimp only [vertexTag] <;> omega
  | terminal t => cases t <;> dsimp only [vertexTag] <;> omega

theorem equal_vertex_cost {q : Nat} (large : 12<2^q) (x y : Vertex)
    (xf : VertexFits q x) (yf : VertexFits q y) : (equalVertex q x y).bitOperations≤15*fee q := by
  have tx:=vertex_tag_small x; have ty:=vertex_tag_small y
  have tag:=nat_school_fee large (vertexTag x) (vertexTag y) (by omega) (by omega)
  have ix:=nat_school_fee large (vertexIndex x) (vertexIndex y) xf.1 yf.1
  have peak:=fits_school_fee large (vertexPeak x) (vertexPeak y) xf.2 yf.2
  dsimp only [equalVertex]; omega

def memberStored {q : Nat} (H : Heap q) (large : 12<2^q) : Nat → Word q → Vertex → BitWork Bool
  | 0,_,_ => ⟨false,4*fee q⟩
  | n+1,ptr,x =>
    let head:=getVertex H large ptr
    let cmp:=equalVertex q x head.value.1
    if cmp.value then ⟨true,head.bitOperations+cmp.bitOperations+6*fee q⟩ else
      let tail:=memberStored H large n head.value.2 x
      ⟨tail.value,head.bitOperations+cmp.bitOperations+tail.bitOperations+6*fee q⟩

theorem member_stored_value {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) :
    (memberStored H large xs.length ptr x).value=true ↔ x∈xs := by
  induction xs generalizing ptr with
  | nil => simp [memberStored]
  | cons y ys ih =>
    have h:=vertices_head H large ptr y ys rep
    have cmp:=equal_vertex_value q x y
    dsimp only [memberStored,List.length_cons]
    rw [h.1]
    by_cases eq : x=y
    · have yes:=(equal_vertex_value q x y).mpr eq
      simp only [yes,if_true,List.mem_cons]
      exact ⟨fun _=>Or.inl eq,fun _=>True.intro⟩
    · have no : (equalVertex q x y).value=false := by
        cases out:(equalVertex q x y).value with
        | false=>rfl
        | true=>exact False.elim (eq (cmp.mp out))
      simp only [no,Bool.false_eq_true,if_false,ih _ h.2,List.mem_cons,eq,false_or]

theorem member_stored_cost {q : Nat} (H : Heap q) (large : 12<2^q) (xs : List Vertex)
    (ptr : Word q) (rep : VerticesRep H large ptr xs) (x : Vertex) (xf : VertexFits q x)
    (all : ∀v∈xs,VertexFits q v) :
    (memberStored H large xs.length ptr x).bitOperations≤(40*xs.length+4)*fee q := by
  induction xs generalizing ptr with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    have h:=vertices_head H large ptr y ys rep
    have t:=ih _ h.2 (fun z hz=>all z (List.mem_cons_of_mem y hz))
    have cmp:=equal_vertex_cost large x y xf (all y List.mem_cons_self)
    dsimp only [memberStored,List.length_cons]
    rw [get_vertex_cost,h.1]
    split <;> simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc] at t ⊢ <;> omega

end CanonicalArena
end Ohlc

