import WitnessConstruction.Gate1
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
namespace Ohlc.WitnessConstruction
open Weighted Tropical Efficient Witness Storage Bit MatrixStore

theorem choose_left_empty {α : Type} (x : Option (α×Int)) : choosePick none x=x := by
  cases x <;> rfl

theorem choose_right_empty {α : Type} (x : Option (α×Int)) : choosePick x none=x := by
  cases x <;> rfl

theorem choose_pick_assoc {α : Type} (a b c : Option (α×Int)) :
    choosePick (choosePick a b) c=choosePick a (choosePick b c) := by
  cases a with
  | none => simp only [choose_left_empty]
  | some a =>
    cases b with
    | none => simp only [choose_left_empty,choose_right_empty]
    | some b =>
      cases c with
      | none => simp only [choose_right_empty]
      | some c =>
        rcases a with ⟨x,u⟩
        rcases b with ⟨y,v⟩
        rcases c with ⟨z,w⟩
        by_cases uv : u≤v <;> by_cases vw : v≤w <;> by_cases uw : u≤w <;>
          simp [choosePick,uv,vw,uw] <;> omega

theorem select_snoc {α : Type} (xs : List α) (x : α) (f : α→Weight) :
    select f (xs++[x])=choosePick (select f xs) (liftPick x (f x)) := by
  induction xs with
  | nil => simp only [List.nil_append,select]; cases f x <;> rfl
  | cons y ys ih => simp only [List.cons_append,select,ih,choose_pick_assoc]

theorem map_choose_pick {α β : Type} (g : α→β) (a b : Option (α×Int)) :
    (choosePick a b).map (fun (k,v) => (g k,v))=
      choosePick (a.map (fun (k,v) => (g k,v))) (b.map (fun (k,v) => (g k,v))) := by
  cases a with
  | none => simp only [choose_left_empty,Option.map_none]
  | some a =>
    cases b with
    | none => simp only [choose_right_empty,Option.map_none]
    | some b =>
      cases a; cases b
      simp only [choosePick,Option.map_some]
      split <;> rfl

theorem select_mapped {α β : Type} (f : β→Weight) (g : α→β) (xs : List α) :
    select f (xs.map g)=(select (fun i => f (g i)) xs).map (fun (k,v) => (g k,v)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,select,ih,map_choose_pick]
    cases f (g x) <;> rfl

/-- Exact left-biased argmin of a stored tropical dot product.
    Recursion builds a prefix in increasing index order, without a native list. -/
def argmin {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n) (i j : Fin n) :
    (m : Nat) → m≤n → BitWork (Option (Fin n×Int))
  | 0,_ => ⟨none,fee q⟩
  | m+1,h =>
    let k : Fin n := ⟨m,by omega⟩
    let x := readEncoded H a dim i k
    let y := readEncoded H b dim k j
    let xy := timesBits (decodeWire x.value) (decodeWire y.value)
    let before := argmin H a b dim i j m (by omega)
    ⟨choosePick before.value (liftPick k xy.value),
      x.bitOperations+y.bitOperations+xy.bitOperations+before.bitOperations+
        school (wordWidth (pickWeight before.value)) (wordWidth xy.value)+16*fee q⟩

theorem argmin_value {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
    (A B : Dense n) (ha : MatrixRep H a dim A) (hb : MatrixRep H b dim B)
    (i j : Fin n) (m : Nat) (hm : m≤n) :
    (argmin H a b dim i j m hm).value=
      select (fun k => times (entries A i k) (entries B k j)) (below n m hm) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    dsimp only [argmin,timesBits]
    rw [read_encoded_value H a dim A ha,read_encoded_value H b dim B hb,ih,below,select_snoc]

theorem argmin_score_bound {q n : Nat} (H : Heap q) (a b : Word q) (dim : Dimension q n)
    (i j : Fin n) (m : Nat) (hm : m≤n) :
    Bounded (2*2^q) (pickWeight (argmin H a b dim i j m hm).value) := by
  induction m with
  | zero => trivial
  | succ m ih =>
    have h := times_bounded (wire_bounded (readEncoded H a dim i ⟨m,by omega⟩).value)
      (wire_bounded (readEncoded H b dim ⟨m,by omega⟩ j).value)
    dsimp only [argmin,timesBits]
    rw [choose_pick_weight,lift_weight]
    exact choose_bounded (ih (by omega)) (by simpa only [Nat.two_mul] using h)

theorem argmin_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a b : Word q)
    (dim : Dimension q n) (i j : Fin n) (m : Nat) (hm : m≤n) :
    (argmin H a b dim i j m hm).bitOperations≤(30*m+1)*fee q := by
  have pos : 1≤q := by cases q with | zero => simp at large | succ p => omega
  induction m with
  | zero => simp [argmin]
  | succ m ih =>
    let x := readEncoded H a dim i ⟨m,by omega⟩
    let y := readEncoded H b dim ⟨m,by omega⟩ j
    have vx := wire_width pos x.value
    have vy := wire_width pos y.value
    have mul := padded_school q _ _ (show wordWidth (decodeWire x.value)≤q+5 by omega)
      (show wordWidth (decodeWire y.value)≤q+5 by omega)
    have hb := times_bounded (wire_bounded x.value) (wire_bounded y.value)
    have hs : Bounded (2*2^q) (times (decodeWire x.value) (decodeWire y.value)) := by
      simpa only [Nat.two_mul] using hb
    have w := scalar_sum_width q _ hs
    have old := scalar_sum_width q _ (argmin_score_bound H a b dim i j m (by omega))
    have cmp := padded_school q _ _
      (show wordWidth (pickWeight (argmin H a b dim i j m (by omega)).value)≤q+5 by omega)
      (show wordWidth (times (decodeWire x.value) (decodeWire y.value))≤q+5 by omega)
    have tail := ih (by omega)
    dsimp only [argmin,timesBits]
    rw [read_encoded_cost,read_encoded_cost]
    dsimp only [x,y] at mul cmp
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one] at tail ⊢
    omega

def zeroPick {q n : Nat} (H : Heap q) (a z : Word q) (dim : Dimension q n) (i j : Fin n) :
    BitWork (Option (Option (Fin n)×Int)) :=
  let k := argmin H z a dim i j n (Nat.le_refl _)
  let p := liftPick (none : Option (Fin n)) (identity n i j)
  let t := k.value.map (fun (r,w) => (some r,w))
  ⟨choosePick p t, k.bitOperations+school (wordWidth (pickWeight p)) (wordWidth (pickWeight t))+12*fee q⟩

theorem zero_pick_value {q n : Nat} (H : Heap q) (a z : Word q) (dim : Dimension q n)
    (A Z : Dense n) (ha : MatrixRep H a dim A) (hz : MatrixRep H z dim Z) (i j : Fin n) :
    (zeroPick H a z dim i j).value=zeroChoice A Z i j := by
  dsimp only [zeroPick,zeroChoice,zeroLabels,select,zeroTerm]
  rw [argmin_value H z a dim Z A hz ha,below_full,select_mapped]
  rfl

theorem map_pick_weight {α β : Type} (f : α→β) (x : Option (α×Int)) :
    pickWeight (x.map (fun (a,b) => (f a,b)))=pickWeight x := by
  cases x <;> rfl

theorem zero_pick_cost {q n : Nat} (H : Heap q) (large : 12<2^q) (a z : Word q)
    (dim : Dimension q n) (i j : Fin n) :
    (zeroPick H a z dim i j).bitOperations≤(30*n+14)*fee q := by
  have scan := argmin_cost H large z a dim i j n (Nat.le_refl _)
  have wide := scalar_sum_width q _ (argmin_score_bound H z a dim i j n (Nat.le_refl _))
  have first : wordWidth (identity n i j)≤q+5 := by
    have hz : wordWidth (.finite 0)≤5 := by simp [wordWidth,intWidth,natWidth,binary_depth_zero]
    have hi : wordWidth .infinity≤5 := by decide
    unfold identity
    split <;> omega
  dsimp only [zeroPick]
  rw [lift_weight,map_pick_weight]
  have cmp := padded_school q _ _ first (show wordWidth (pickWeight (argmin H z a dim i j n (Nat.le_refl _)).value)≤q+5 by omega)
  simp only [Nat.add_mul] at scan ⊢
  omega

end Ohlc.WitnessConstruction

